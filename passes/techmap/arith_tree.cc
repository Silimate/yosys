/**
 * Replaces chains of $add/$sub/$alu and $macc cells with carry-save compression trees
 *
 * Terminology:
 * - parent:    Cells that consume another cell's output
 * - chainable: Adds/subs with no carry-out usage
 * - chain:     Connected path of chainable cells
 */

#include "kernel/compressor_tree.h"
#include "kernel/ff.h"
#include "kernel/macc.h"
#include "kernel/modtools.h"
#include "kernel/newcelltypes.h"
#include "kernel/sigtools.h"
#include "kernel/yosys.h"

#include <queue>

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct ArithTreeOptions {
	CompressorTree::Strategy strategy = CompressorTree::Strategy::PREFER_42;
	CompressorTree::FinalMode final_mode = CompressorTree::FinalMode::RIPPLE;
	bool fma_fusion = true;
	// A compressor level costs roughly fixed depth at any width, so
	// compression only pays when it removes a wide carry-propagate adder.
	int min_width = 0;
	// Hold late operands out of the tree until the level they arrive at
	bool schedule_arrival = false;
	// Place links and leaf operands at the column they enter the sum at, rather
	// than requiring every one of them to start at the result's LSB
	bool bit_offsets = false;
	// Chain a difference whose consumer sign-extends it by copying its MSB
	bool sext_links = false;
	// Chain signed sums whose result is exact read as signed
	bool signed_links = false;
	// Schedule at a library full adder's depths (see CompressorTree::fa_depths)
	bool cell_fa = false;
	// Expand a product a chain is the only reader of into the chain's own tree
	bool fma_chains = false;
	// Chain each $neg as the difference 0 - A
	bool neg_links = false;
	// Sum signed operands' sign extensions as one constant row
	bool sext_const = false;
	// Take a product by a constant as one row per signed digit of the constant
	bool const_digits = false;
};

// -neg-links: a negation is a difference from zero, which the chain rules already cover
static pool<IdString> neg_to_sub(Module *module)
{
	pool<IdString> rewritten;
	for (auto cell : module->cells()) {
		if (cell->type != ID($neg))
			continue;
		cell->type = ID($sub);
		cell->setPort(ID::B, cell->getPort(ID::A));
		cell->setPort(ID::A, State::S0);
		cell->setParam(ID::B_SIGNED, cell->getParam(ID::A_SIGNED));
		cell->fixup_parameters();
		rewritten.insert(cell->name);
	}
	return rewritten;
}

// A rewritten negation that joined no tree goes back to the $neg it was
static void sub_to_neg(Module *module, const pool<IdString> &rewritten)
{
	int chained = 0;
	for (auto name : rewritten) {
		Cell *cell = module->cell(name);
		if (cell == nullptr) {
			chained++;
			continue;
		}
		if (cell->type != ID($sub) || !cell->getPort(ID::A).is_fully_zero())
			continue;
		cell->type = ID($neg);
		cell->setPort(ID::A, cell->getPort(ID::B));
		cell->unsetPort(ID::B);
		cell->unsetParam(ID::B_SIGNED);
		cell->unsetParam(ID::B_WIDTH);
		cell->fixup_parameters();
	}
	if (chained)
		log("Chained %d negation(s) into trees in %s.\n", chained, module);
}

// Widen each adder back over the low bits opt_expr stripped from it, so the adder feeding it has one reader
static void rejoin_stripped_lsbs(Module *module, bool signed_links)
{
	SigMap sigmap(module);
	dict<SigBit, std::pair<Cell *, int>> sum_bit;
	pool<Cell *> rejoined;
	auto index = [&](Cell *cell) {
		SigSpec y = sigmap(cell->getPort(ID::Y));
		for (int i = 0; i < GetSize(y); i++)
			sum_bit[y[i]] = {cell, i};
	};
	for (auto cell : module->cells())
		if (cell->type.in(ID($add), ID($sub)))
			index(cell);

	// Every cell's drivers and readers, kept current across rejoins
	dict<SigBit, Cell *> driver;
	dict<SigBit, pool<Cell *>> readers;
	auto index_ports = [&](Cell *cell) {
		for (auto &[name, sig] : cell->connections())
			for (auto bit : sigmap(sig)) {
				if (cell->output(name))
					driver[bit] = cell;
				if (cell->input(name) && bit.wire)
					readers[bit].insert(cell);
			}
	};
	for (auto cell : module->cells())
		index_ports(cell);
	// The inputs that reach a cell's output before the next clock edge: all of them, but
	// only the asynchronous controls of a clocked flop. Flops keep their own, so cache it.
	dict<Cell *, SigSpec> ff_fanin;
	auto fanin = [&](Cell *cell) {
		bool is_ff = StaticCellTypes::categories.is_ff(cell->type);
		if (is_ff && ff_fanin.count(cell))
			return ff_fanin.at(cell);
		SigSpec sig;
		if (is_ff) {
			FfData ff(nullptr, cell);
			if (ff.has_clk || ff.has_gclk) {
				if (ff.has_arst)
					sig.append(ff.sig_arst);
				if (ff.has_aload)
					sig.append({ff.sig_aload, ff.sig_ad});
				if (ff.has_sr)
					sig.append({ff.sig_set, ff.sig_clr});
				return ff_fanin[cell] = sigmap(sig);
			}
		}
		for (auto &[name, conn] : cell->connections())
			if (cell->input(name))
				sig.append(conn);
		sig = sigmap(sig);
		if (is_ff)
			ff_fanin[cell] = sig;
		return sig;
	};
	// Whether `parent`'s output depends on one of `bits` within a cycle. A search that runs
	// past its own budget, or the module's, answers yes, which only forgoes a rejoin.
	int module_budget = 1000000;
	auto in_fanin = [&](Cell *parent, const pool<SigBit> &bits) {
		pool<Cell *> seen = {parent};
		std::vector<Cell *> todo = {parent};
		while (!todo.empty()) {
			Cell *cell = todo.back();
			todo.pop_back();
			for (auto bit : fanin(cell)) {
				if (bits.count(bit))
					return true;
				auto it = driver.find(bit);
				if (it == driver.end() || !seen.insert(it->second).second)
					continue;
				if (GetSize(seen) > 5000 || --module_budget < 0)
					return true;
				todo.push_back(it->second);
			}
		}
		return false;
	};

	// Widen `parent` over the low bits opt_expr stripped below one of its ports, if any
	auto try_rejoin = [&](Cell *parent) {
		// Zeros below a signed port scale it like an unsigned one, but only -signed-links can chain the result
		if (!parent->type.in(ID($add), ID($sub)) || (!signed_links && parent->getParam(ID::A_SIGNED).as_bool()))
			return false;
		for (auto port : {ID::A, ID::B}) {
			// A subtrahend's low bits would come out negated, so only widen over a minuend
			if (port == ID::B && parent->type == ID($sub))
				continue;
			// The port must start with the child's sum above bits it no longer covers
			SigSpec x = sigmap(parent->getPort(port));
			if (x.empty() || !sum_bit.count(x[0]))
				continue;
			auto [child, k] = sum_bit.at(x[0]);
			SigSpec y = child->getPort(ID::Y);
			if (k == 0 || rejoined.count(child) || GetSize(x) < GetSize(y) - k ||
			    x.extract(0, GetSize(y) - k) != sigmap(y.extract_end(k)))
				continue;
			// A parent that also reads those low bits would end up reading its own sum,
			// and so would any other reader of them that feeds the parent
			pool<SigBit> low = sigmap(y.extract(0, k)).to_sigbit_pool();
			bool read = false;
			for (auto bit : low)
				read |= readers.count(bit) > 0;
			if (read && in_fanin(parent, low))
				continue;

			// Adding zeros below the other operand passes the child's low bits through the parent's sum
			IdString other = port == ID::A ? ID::B : ID::A;
			Wire *wire = module->addWire(module->uniquify(child->name.str() + "_low"), k); // SILIMATE: Improve the naming
			child->setPort(ID::Y, {y.extract_end(k), wire});
			parent->setPort(port, {parent->getPort(port), wire});
			parent->setPort(other, {parent->getPort(other), SigSpec(State::S0, k)});
			parent->setPort(ID::Y, {parent->getPort(ID::Y), y.extract(0, k)});
			parent->fixup_parameters();
			rejoined.insert(child);
			index(child);
			index(parent);
			index_ports(child);
			index_ports(parent);
			return true;
		}
		return false;
	};

	// A rejoined parent now carries its child's low bits below its own, which its
	// readers may in turn rejoin. -signed-links follows that up the chain, so a
	// truncated sum's dropped bits move to the chain's root instead of stopping at
	// whichever adder the cell order reached first and ending the chain there.
	std::vector<Cell *> work;
	auto follow = [&](Cell *parent) {
		if (signed_links)
			for (auto bit : sigmap(parent->getPort(ID::Y)))
				for (auto r : readers[bit])
					work.push_back(r);
	};
	for (auto parent : module->cells())
		if (try_rejoin(parent))
			follow(parent);
	while (!work.empty()) {
		Cell *parent = work.back();
		work.pop_back();
		if (try_rejoin(parent))
			follow(parent);
	}
}

struct ArithTreeWorker {
	const ArithTreeOptions &opt;
	Module *module;
	SigMap sigmap;
	// -neg-links: the $neg cells rewritten as 0 - A for this pass
	const pool<IdString> &negs;

	dict<SigBit, pool<Cell *>> bit_consumers;
	dict<SigBit, int> fanout;
	dict<SigBit, Cell *> bit_driver;
	dict<SigBit, int> arrival_cache;
	dict<Cell *, uint64_t> bound_cache;
	// -signed-links: exact result range of each add or sub, see cell_range()
	using i128 = __int128;
	struct Range {
		i128 lo = 0, hi = 0;
		bool known = false;
	};
	dict<Cell *, Range> range_cache;
	pool<Cell *> arrival_visiting;

	pool<Cell *> addsub;
	pool<Cell *> alu;
	pool<Cell *> macc;
	pool<Cell *> sext_linked;
	// Links that may drop a carry or sign, and the consumer column it falls at
	dict<Cell *, int> lossy;
	pool<Cell *> fused;
	// SILIMATE: final adders built under -final prefix-cmos, and those kept as an AND/OR
	// prefix network because a late product reaches them past the tree
	int prefix_cmos = 0, prefix_kept = 0;
	// -signed-links: signed trees built narrower than their root's result
	int narrowed = 0;

	struct Operand {
		SigSpec sig;
		bool is_signed;
		bool negate;
		// With FMA, when both factors are set, the operand represents a product to
		// be expanded into partial products at extraction time, is_signed then
		// applies to factor_a, and factor_b carries its own signedness
		SigSpec factor_b; // empty for regular operands
		bool factor_b_signed = false;
		// Column the operand's LSB lands in, i.e. it contributes value << offset
		int offset = 0;
	};

	ArithTreeWorker(const ArithTreeOptions &opt, Module *module, const pool<IdString> &negs) :
		opt(opt), module(module), sigmap(module), negs(negs)
	{
		// Build traversal data
		for (auto cell : module->cells()) {
			for (auto &[name, sig] : cell->connections()) {
				if (cell->input(name)) {
					for (auto bit : sigmap(sig)) {
						bit_consumers[bit].insert(cell);
					}
				}
				if (cell->output(name))
					for (auto bit : sigmap(sig))
						bit_driver[bit] = cell;
			}
		}

		for (auto &[sig, consumers] : bit_consumers)
			fanout[sig] = consumers.size();

		for (auto wire : module->wires())
			if (wire->port_output)
				for (auto bit : sigmap(SigSpec(wire)))
					fanout[bit]++;

		// Collect cell data
		for (auto cell : module->cells()) {
			if (is_addsub(cell))
				addsub.insert(cell);
			else if (is_alu(cell))
				alu.insert(cell);
			else if (is_macc(cell))
				macc.insert(cell);
		}
	}

	static int clog2(int n)
	{
		int r = 0;
		while ((1 << r) < n)
			r++;
		return r;
	}

	// Compressor levels a row of `rows` operands takes to reach two
	static int tree_levels(int rows)
	{
		int levels = 0;
		for (double n = rows; n > 2; n = std::ceil(n * 2.0 / 3.0))
			levels++;
		return levels;
	}

	// Gate delays across a carry-propagate adder, taken as parallel-prefix since
	// that is what a wide $add lowers to
	static int adder_levels(int width) { return 2 * std::max(1, clog2(width)); }

	// Partial-product rows a $macc reduces, i.e. its addends plus a row per
	// multiplied bit
	static int macc_rows(Cell *cell)
	{
		Macc macc;
		macc.from_cell(cell);
		int rows = 0;
		for (auto &term : macc.terms)
			rows += GetSize(term.in_b) ? std::min(GetSize(term.in_a), GetSize(term.in_b)) : 1;
		return rows;
	}

	// Depth of a cell's own logic in gate delays. Word-level cells survive to the
	// netlist as the network they stand for, so each is costed as that network: a
	// prefix adder is logarithmic in its width, a multiplier is a compressor tree
	// over its rows plus that adder, and a shifter is a mux level per amount bit.
	int cell_levels(Cell *cell)
	{
		auto w = [&](IdString port) { return cell->hasPort(port) ? GetSize(cell->getPort(port)) : 1; };

		if (cell->type.in(ID($add), ID($sub), ID($alu), ID($neg)))
			return adder_levels(w(ID::Y));
		if (cell->type == ID($mul))
			return 2 * tree_levels(std::min(w(ID::A), w(ID::B))) + adder_levels(w(ID::Y));
		if (cell->type.in(ID($macc), ID($macc_v2)))
			return 2 * tree_levels(macc_rows(cell)) + adder_levels(w(ID::Y));
		// Restoring division is a subtract and a select per result bit
		if (cell->type.in(ID($div), ID($mod), ID($divfloor), ID($modfloor)))
			return w(ID::Y) * (adder_levels(w(ID::Y)) + 1);
		if (cell->type.in(ID($shl), ID($shr), ID($sshl), ID($sshr), ID($shift), ID($shiftx)))
			return std::max(1, w(ID::B));
		if (cell->type.in(ID($lt), ID($le), ID($gt), ID($ge)))
			return adder_levels(std::max(w(ID::A), w(ID::B)));
		if (cell->type.in(ID($eq), ID($ne), ID($eqx), ID($nex)))
			return 1 + clog2(std::max(w(ID::A), w(ID::B)));
		if (cell->type.in(ID($reduce_and), ID($reduce_or), ID($reduce_xor), ID($reduce_xnor), ID($reduce_bool),
				  ID($logic_and), ID($logic_or), ID($logic_not)))
			return 1 + clog2(w(ID::A));
		if (cell->type == ID($pmux))
			return 1 + clog2(w(ID::S));
		if (cell->type == ID($fa))
			return 2;
		return 1; // bitwise logic, muxes, and anything unmodelled
	}

	// State elements end the walk: their outputs are there when the cycle starts
	bool is_start(Cell *cell)
	{
		return StaticCellTypes::Compat::mem_ff(cell->type) || cell->type.in(ID($anyseq), ID($anyconst));
	}

	// Arrival of `bit` in gate delays, memoised across the whole module. The walk
	// is post-order over driver cells on an explicit stack, as a long combinational
	// chain would overflow the native one.
	int arrival(SigBit bit)
	{
		// A cell being walked, its inputs, and the latest arrival among those seen so far
		struct Frame {
			Cell *cell;
			SigSpec inputs;
			int next = 0, in = 0;
		};
		std::vector<Frame> stack;

		// Settle `b` into `out` from the memo or as a start point, or push its driver
		int out = 0;
		auto visit = [&](SigBit b) {
			b = sigmap(b);
			auto cached = arrival_cache.find(b);
			if (cached != arrival_cache.end()) {
				out = cached->second;
				return false;
			}

			auto driven = bit_driver.find(b);
			if (!b.is_wire() || driven == bit_driver.end() || is_start(driven->second)) {
				out = arrival_cache[b] = 0;
				return false;
			}

			// A bit already on the stack is part of a combinational loop, which has no
			// arrival to speak of; treat it as a start point rather than walking it again
			Cell *cell = driven->second;
			if (!arrival_visiting.insert(cell).second) {
				out = 0;
				return false;
			}

			SigSpec inputs;
			for (auto &[name, sig] : cell->connections())
				if (cell->input(name))
					inputs.append(sig);
			stack.push_back({cell, sigmap(inputs)});
			return true;
		};

		visit(bit);
		while (!stack.empty()) {
			Frame &top = stack.back();
			if (top.next < GetSize(top.inputs)) {
				// Descend into the next input's driver unless that input is settled; a
				// push may reallocate the stack, so `top` is not used after one
				if (visit(top.inputs[top.next++]))
					continue;
			} else {
				// With every input in, the cell's outputs arrive its own depth later
				out = top.in + cell_levels(top.cell);
				arrival_visiting.erase(top.cell);
				for (auto &[name, sig] : top.cell->connections())
					if (top.cell->output(name))
						for (auto b : sigmap(sig))
							arrival_cache[b] = out;
				stack.pop_back();
				if (stack.empty())
					break;
			}
			// Fold the settled arrival into the cell waiting on it
			stack.back().in = std::max(stack.back().in, out);
		}
		return out;
	}

	int arrival(const SigSpec &sig)
	{
		int a = 0;
		for (auto bit : sigmap(sig))
			a = std::max(a, arrival(bit));
		return a;
	}

	bool is_addsub(Cell *cell) {
		return cell->type == ID($add) || cell->type == ID($sub);
	}

	bool is_alu(Cell *cell) {
		return cell->type == ID($alu);
	}

	bool is_macc(Cell *cell) {
		return cell->type == ID($macc) || cell->type == ID($macc_v2);
	}

	bool is_sub(Cell *cell) {
		SigSpec bi = sigmap(cell->getPort(ID::BI));
		SigSpec ci = sigmap(cell->getPort(ID::CI));
		return GetSize(bi) == 1 && bi[0] == State::S1 && GetSize(ci) == 1 && ci[0] == State::S1;
	}

	bool is_add(Cell *cell)
	{
		SigSpec bi = sigmap(cell->getPort(ID::BI));
		SigSpec ci = sigmap(cell->getPort(ID::CI));
		return GetSize(bi) == 1 && bi[0] == State::S0 && GetSize(ci) == 1 && ci[0] == State::S0;
	}

	bool is_chainable(Cell *cell)
	{
		if (!(is_add(cell) || is_sub(cell)))
			return false;
		for (auto bit : sigmap(cell->getPort(ID::X)))
			if (fanout.count(bit) && fanout[bit] > 0)
				return false;
		for (auto bit : sigmap(cell->getPort(ID::CO)))
			if (fanout.count(bit) && fanout[bit] > 0)
				return false;
		return true;
	}

	// Bits an unsigned read of `sig` can set, below its constant-zero top
	int value_width(const SigSpec &sig)
	{
		int w = GetSize(sig);
		while (w > 0 && sig[w - 1] == State::S0)
			w--;
		return w;
	}

	// The unsigned sum, product or mux whose low result bits `sig` reads below its
	// constant-zero top, or nullptr
	Cell *bound_driver(const SigSpec &sig_in)
	{
		SigSpec sig = sigmap(sig_in);
		int w = value_width(sig);
		auto d = w ? bit_driver.find(sig[0]) : bit_driver.end();
		if (d == bit_driver.end() || !(d->second->type.in(ID($add), ID($mul), ID($mux)) || (is_alu(d->second) && is_add(d->second))))
			return nullptr;
		SigSpec y = sigmap(d->second->getPort(ID::Y));
		return GetSize(y) >= w && y.extract(0, w) == sig.extract(0, w) ? d->second : nullptr;
	}

	// Largest value an unsigned read of `sig` takes. A low slice of an unsigned sum or
	// product is bounded by that cell's operands, which can be tighter than its width:
	// three terms of 29, 28 and 27 bits fit in 30. UINT64_MAX when nothing below 64
	// bits is known.
	uint64_t value_bound(const SigSpec &sig)
	{
		int w = value_width(sigmap(sig));
		uint64_t full = w >= 64 ? UINT64_MAX : (uint64_t(1) << w) - 1;
		Cell *d = bound_driver(sig);
		auto it = d ? bound_cache.find(d) : bound_cache.end();
		return it == bound_cache.end() ? full : std::min(full, it->second);
	}

	// Largest value an unsigned sum, product or mux computes before its Y truncates it.
	// Its drivers are bounded first off an explicit stack: an add or mux chain would
	// otherwise recurse once per link and overflow the native one. A driver still
	// open closes a combinational loop, so it reads at its width.
	uint64_t cell_bound(Cell *top)
	{
		std::vector<Cell *> todo = {top};
		pool<Cell *> open;
		while (!todo.empty()) {
			Cell *cell = todo.back();
			if (bound_cache.count(cell)) {
				todo.pop_back();
				continue;
			}
			if (open.insert(cell).second) {
				for (auto port : {ID::A, ID::B})
					if (Cell *d = bound_driver(cell->getPort(port)); d && !bound_cache.count(d) && !open.count(d))
						todo.push_back(d);
				continue;
			}
			todo.pop_back();
			uint64_t a = value_bound(cell->getPort(ID::A)), b = value_bound(cell->getPort(ID::B)), r = std::max(a, b);
			if (cell->type != ID($mux)) {
				bool ovf = cell->type == ID($mul) ? __builtin_mul_overflow(a, b, &r) : __builtin_add_overflow(a, b, &r);
				if (ovf || cell->getParam(ID::A_SIGNED).as_bool() || cell->getParam(ID::B_SIGNED).as_bool())
					r = UINT64_MAX;
			}
			bound_cache[cell] = r;
		}
		return bound_cache.at(top);
	}

	// A link truncates its result at its own Y width, so flattening it into a wider
	// consumer is only sound when that truncation provably never fires. This is the
	// same question macc_may_overflow() answers for the structurally identical $macc
	// merge in alumacc, answered from operand widths and, failing that, from the
	// operands' own bounds.
	bool link_may_overflow(Cell *link)
	{
		// Only unsigned addition has a bound this simple. Subtraction borrows below
		// zero and wraps into the discarded bits, and a signed operand changes what
		// those bits mean, so neither is proven here.
		if (!(link->type == ID($add) || (is_alu(link) && is_add(link))))
			return true;
		if (link->getParam(ID::A_SIGNED).as_bool() || link->getParam(ID::B_SIGNED).as_bool())
			return true;

		// a + b never needs more than one bit beyond the wider operand, since
		// (2**wa - 1) + (2**wb - 1) < 2**(max(wa, wb) + 1).
		int wa = GetSize(link->getPort(ID::A)), wb = GetSize(link->getPort(ID::B));
		int need = wb ? std::max(wa, wb) + 1 : wa;
		int yw = GetSize(link->getPort(ID::Y));
		return yw < need && !fits_below(link, yw);
	}

	// Whether an unsigned add's result provably stays under 2**w, leaving its bits
	// from w up always zero
	bool fits_below(Cell *link, int w)
	{
		if (!(link->type == ID($add) || (is_alu(link) && is_add(link))))
			return false;
		uint64_t b = cell_bound(link);
		return b != UINT64_MAX && (w >= 64 || (b >> w) == 0);
	}

	// Whether a link's low `width` result bits, read as signed, are its exact sum. An
	// unsigned difference with a bit to spare for the borrow is, since a - b lies
	// strictly between -2**wb and 2**wa; wreduce narrows an unsigned $sub to exactly
	// this width and copies the MSB into the bits above. -signed-links extends this
	// to any sum or difference whose operand ranges fit, which is how wreduce leaves
	// a signed a + b: one bit wider than its wider operand.
	bool link_exact_signed(Cell *link, int width)
	{
		bool sub = link->type == ID($sub) || (is_alu(link) && is_sub(link));
		bool add = link->type == ID($add) || (is_alu(link) && is_add(link));
		bool sa = link->getParam(ID::A_SIGNED).as_bool(), sb = link->getParam(ID::B_SIGNED).as_bool();
		int wa = GetSize(link->getPort(ID::A)), wb = GetSize(link->getPort(ID::B));
		if (!opt.signed_links)
			return sub && !sa && !sb && width > std::max(wa, wb);
		return (add || sub) && fits(cell_range(link), width, true);
	}

	// Values a `w`-bit read takes, unknown past 120 bits
	static Range width_range(int w, bool is_signed)
	{
		if (w > 120)
			return {};
		if (w == 0)
			return {0, 0, true};
		if (is_signed)
			return {-(i128(1) << (w - 1)), (i128(1) << (w - 1)) - 1, true};
		return {0, (i128(1) << w) - 1, true};
	}

	// Whether every value in `r` survives a `w`-bit read
	static bool fits(const Range &r, int w, bool is_signed)
	{
		if (!r.known || w < 1)
			return false;
		if (w > 124)
			return true;
		if (is_signed)
			return r.lo >= -(i128(1) << (w - 1)) && r.hi < (i128(1) << (w - 1));
		return r.lo >= 0 && r.hi < (i128(1) << w);
	}

	bool is_range_cell(Cell *cell)
	{
		return cell->type.in(ID($add), ID($sub)) || (is_alu(cell) && (is_add(cell) || is_sub(cell)));
	}

	// The add or sub whose low result bits a port reads, after dropping the constant
	// zeros below the port (which only scale it, `shift` receiving how far) and above
	// an unsigned read or the MSB copies above a signed one (which only extend it).
	// `core` receives the bits left and `is_signed` how they read.
	Cell *range_driver(const SigSpec &port, bool &is_signed, SigSpec &core, int &shift)
	{
		core = sigmap(port);
		shift = 0;
		while (GetSize(core) > 1 && core[0] == State::S0) {
			core.remove(0, 1);
			shift++;
		}
		while (is_signed && GetSize(core) > 1 && core[GetSize(core) - 1] == core[GetSize(core) - 2])
			core.remove(GetSize(core) - 1);
		if (is_signed && GetSize(core) > 0 && core[GetSize(core) - 1] == State::S0)
			is_signed = false;
		while (!is_signed && GetSize(core) > 0 && core[GetSize(core) - 1] == State::S0)
			core.remove(GetSize(core) - 1);
		auto d = GetSize(core) ? bit_driver.find(core[0]) : bit_driver.end();
		if (d == bit_driver.end() || !is_range_cell(d->second))
			return nullptr;
		SigSpec y = sigmap(d->second->getPort(ID::Y));
		return GetSize(y) >= GetSize(core) && y.extract(0, GetSize(core)) == core ? d->second : nullptr;
	}

	// Values a read of `sig` takes: its driver's exact range when the bits it reads
	// hold that range, otherwise every value its width allows
	Range sig_range(const SigSpec &sig, bool is_signed)
	{
		SigSpec core;
		int shift;
		Cell *d = range_driver(sig, is_signed, core, shift);
		Range r = width_range(GetSize(core), is_signed);
		auto it = d ? range_cache.find(d) : range_cache.end();
		if (it != range_cache.end() && fits(it->second, GetSize(core), is_signed))
			r = it->second;
		if (!r.known || GetSize(core) + shift > 120)
			return {};
		return {r.lo * (i128(1) << shift), r.hi * (i128(1) << shift), true};
	}

	Range port_range(Cell *cell, IdString port)
	{
		return sig_range(cell->getPort(port), cell->getParam(port == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool());
	}

	// Bits the larger magnitude in `r` needs
	static int magnitude_bits(const Range &r)
	{
		i128 m = std::max(r.lo < 0 ? -r.lo : r.lo, r.hi < 0 ? -r.hi : r.hi);
		int bits = 0;
		for (; m; m >>= 1)
			bits++;
		return bits;
	}

	// sig_range, once the add or sub driving `sig` is ranged
	Range driven_range(const SigSpec &sig, bool is_signed)
	{
		bool read_signed = is_signed;
		SigSpec core;
		int shift;
		if (Cell *d = range_driver(sig, read_signed, core, shift))
			cell_range(d);
		return sig_range(sig, is_signed);
	}

	// Exact range of the sum a tree's operands make, before its result truncates it
	Range operands_range(const std::vector<Operand> &operands)
	{
		Range sum{0, 0, true};
		for (auto &op : operands) {
			Range r = driven_range(op.sig, op.is_signed);
			if (r.known && GetSize(op.factor_b)) {
				Range b = driven_range(op.factor_b, op.factor_b_signed);
				if (!b.known || magnitude_bits(r) + magnitude_bits(b) > 120)
					return {};
				i128 c[] = {r.lo * b.lo, r.lo * b.hi, r.hi * b.lo, r.hi * b.hi};
				r = {*std::min_element(c, c + 4), *std::max_element(c, c + 4), true};
			}
			if (!r.known || magnitude_bits(r) + op.offset > 120)
				return {};
			if (op.negate)
				r = {-r.hi, -r.lo, true};
			sum = {sum.lo + r.lo * (i128(1) << op.offset), sum.hi + r.hi * (i128(1) << op.offset), true};
			if (magnitude_bits(sum) > 124)
				return {};
		}
		return sum;
	}

	// Exact range of an add or sub's result before its Y truncates it. A sum declared
	// just wide enough for its operands' real ranges, as a hand-written constant
	// product is, then still reads as exact. Its drivers are ranged first off an
	// explicit stack, as cell_bound() does for unsigned bounds.
	Range cell_range(Cell *top)
	{
		std::vector<Cell *> todo = {top};
		pool<Cell *> open;
		while (!todo.empty()) {
			Cell *cell = todo.back();
			if (range_cache.count(cell)) {
				todo.pop_back();
				continue;
			}
			if (open.insert(cell).second) {
				for (auto port : {ID::A, ID::B}) {
					bool is_signed = cell->getParam(port == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
					SigSpec core;
					int shift;
					if (Cell *d = range_driver(cell->getPort(port), is_signed, core, shift); d && !range_cache.count(d) && !open.count(d))
						todo.push_back(d);
				}
				continue;
			}
			todo.pop_back();
			Range a = port_range(cell, ID::A), b = port_range(cell, ID::B), r;
			bool sub = cell->type == ID($sub) || (is_alu(cell) && is_sub(cell));
			if (a.known && b.known)
				r = sub ? Range{a.lo - b.hi, a.hi - b.lo, true} : Range{a.lo + b.lo, a.hi + b.hi, true};
			range_cache[cell] = r;
		}
		return range_cache.at(top);
	}

	// Whether `parent` reads `sig` only at `offset` in `port` and as copies of its MSB
	// above it, through the parent's result width, or through the port's own top when
	// the port is signed and so extends that MSB on its own (-signed-links)
	bool sign_extends(Cell *parent, IdString port, int offset, const SigSpec &sig)
	{
		SigSpec p = sigmap(parent->getPort(port));
		SigSpec other = sigmap(parent->getPort(port == ID::A ? ID::B : ID::A));
		int top = offset + GetSize(sig);
		bool port_signed = opt.signed_links && parent->getParam(port == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
		if ((!port_signed && GetSize(p) < GetSize(parent->getPort(ID::Y))) || !p.extract(0, offset).extract(sig).empty() ||
		    !other.extract(sig).empty())
			return false;
		return p.extract_end(top) == SigSpec(sig[GetSize(sig) - 1], GetSize(p) - top);
	}

	// Bit position inside a `parent` port at which a child's live result bits `y`
	// appear, with `port` receiving that port's name. -1 when they are not exactly one
	// ascending run in exactly one port, since then they have no single scale factor.
	// The offset is what makes a partial link exact: the child's sum enters the parent
	// scaled by 2**offset, so every operand of the child does too.
	int link_offset(const SigSpec &y, Cell *parent, IdString &port)
	{
		int n = GetSize(y), offset = -1;
		for (auto name : {ID::A, ID::B}) {
			SigSpec p = sigmap(parent->getPort(name));
			for (int i = 0; i + n <= GetSize(p); i++) {
				if (p[i] != y[0] || p.extract(i, n) != y)
					continue;
				if (offset >= 0)
					return -1;
				offset = i;
				port = name;
			}
		}
		return offset;
	}

	// Whether `sig` is the low bits of one of `parent`'s operand ports with only
	// constant zeros above it, which is the one partial coverage a reading based at
	// the result LSB still gets right: those zeros contribute nothing, so the link
	// keeps weight 1 and hides no operand.
	bool covers_port_low(Cell *parent, const SigSpec &sig, IdString &port)
	{
		for (auto name : {ID::A, ID::B}) {
			SigSpec p = sigmap(parent->getPort(name));
			if (GetSize(p) >= GetSize(sig) && p.extract(0, GetSize(sig)) == sig &&
			    p.extract_end(GetSize(sig)).is_fully_zero()) {
				port = name;
				return true;
			}
		}
		return false;
	}

	Cell *sole_chainable_consumer(Cell *cell, const pool<Cell *> &candidates, int &offset)
	{
		// Top bits a link's bound proves zero may go unread: opt_signif narrows the
		// consumer past them before wreduce trims them, and dropping zeros loses nothing
		SigSpec sig = sigmap(cell->getPort(ID::Y));
		int live = GetSize(sig);
		while (live > 1 && !fanout.count(sig[live - 1]) && fits_below(cell, live - 1))
			live--;
		sig = sig.extract(0, live);
		offset = 0;
		Cell *consumer = nullptr;
		for (auto bit : sig) {
			if (!fanout.count(bit) || fanout[bit] != 1)
				return nullptr;
			if (!bit_consumers.count(bit) || bit_consumers[bit].size() != 1)
				return nullptr;

			Cell *c = *bit_consumers[bit].begin();
			if (!candidates.count(c))
				return nullptr;

			if (consumer == nullptr)
				consumer = c;
			else if (consumer != c)
				return nullptr;
		}
		if (consumer == nullptr)
			return nullptr;

		// Where the link lands in its consumer. A link sitting above its port's LSB is
		// only representable once operands carry a column, so without -bit-offsets it
		// is refused: reading such a port as a value based at the result LSB both
		// misplaces the link's own operands and drops the bits beside it.
		IdString port;
		if (opt.bit_offsets) {
			offset = link_offset(sig, consumer, port);
			if (offset < 0)
				return nullptr;
			// A signed port extends from its own MSB, not from any run inside it, so
			// only a link covering the whole port can be split off one. -signed-links
			// also takes a link topping the port, or with only copies of its MSB above:
			// the port then reads it as signed, scaled by the bits below it.
			IdString port_signed = (port == ID::A) ? ID::A_SIGNED : ID::B_SIGNED;
			SigSpec x = sigmap(consumer->getPort(port));
			int top = offset + GetSize(sig);
			if (GetSize(x) != GetSize(sig) && consumer->getParam(port_signed).as_bool() &&
			    (!opt.signed_links || x.extract_end(top) != SigSpec(sig[GetSize(sig) - 1], GetSize(x) - top)))
				return nullptr;
		} else if (!covers_port_low(consumer, sig, port)) {
			return nullptr;
		}

		// The link's bits anywhere else in the consumer drop out with it, which only MSB
		// copies sign-extending a difference that is exact read as signed survive
		SigSpec rest = sigmap(consumer->getPort(port == ID::A ? ID::B : ID::A));
		SigSpec own = sigmap(consumer->getPort(port));
		own.remove(offset, GetSize(sig));
		rest.append(own);
		bool sext = false;
		if (!rest.extract(sig).empty()) {
			if (!opt.sext_links || !opt.bit_offsets || !sign_extends(consumer, port, offset, sig) ||
			    !link_exact_signed(cell, GetSize(sig)))
				return nullptr;
			sext = true;
			sext_linked.insert(cell);
		}

		// A link whose field stops below its root's MSB discards a carry the wider
		// root would otherwise see, since (x % 2**link) % 2**root == x % 2**root
		// only when root <= offset + link. Flatten it anyway when the link cannot
		// reach that carry, but only if the consumer zero-extends it: a sign-extended
		// narrow link means something different from the full-width sum that replaces it.
		// -signed-links: a signed port the link tops sign-extends it instead, which the
		// sum replacing it matches when the link's bits hold that sum exactly as signed.
		// MSB copies in an unsigned port only extend the link up to that port's top.
		int port_width = GetSize(consumer->getPort(port)), top = sext ? port_width : offset + GetSize(sig);
		bool reads_signed = consumer->getParam(port == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
		bool exact = !reads_signed && !link_may_overflow(cell);
		if (sext)
			exact = reads_signed;
		else if (opt.signed_links && reads_signed)
			exact = top == port_width && link_exact_signed(cell, GetSize(sig));
		if (!exact) {
			if (top < GetSize(consumer->getPort(ID::Y)))
				return nullptr;
			lossy[cell] = top;
		}
		return consumer;
	}

	dict<Cell *, Cell *> find_parents(const pool<Cell *> &candidates, dict<Cell *, int> &link_off)
	{
		dict<Cell *, Cell *> parent_of;
		for (auto cell : candidates) {
			int offset = 0;
			Cell *consumer = sole_chainable_consumer(cell, candidates, offset);
			if (consumer && consumer != cell) {
				parent_of[cell] = consumer;
				link_off[cell] = offset;
			}
		}
		return parent_of;
	}

	std::pair<dict<Cell *, pool<Cell *>>, pool<Cell *>> invert_parent_map(const dict<Cell *, Cell *> &parent_of)
	{
		dict<Cell *, pool<Cell *>> children_of;
		pool<Cell *> has_parent;
		for (auto &[child, parent] : parent_of) {
			children_of[parent].insert(child);
			has_parent.insert(child);
		}
		return {children_of, has_parent};
	}

	// The root can be wider than a link's consumer, so a lossy link whose field stops below
	// the root's MSB is cut off here, to root a chain of its own
	pool<Cell *> collect_chain(Cell *root, dict<Cell *, pool<Cell *>> &children_of, const dict<Cell *, int> &link_off,
				   std::vector<Cell *> &roots)
	{
		pool<Cell *> chain;
		std::queue<std::pair<Cell *, int>> q; // each cell and the root's width above its LSB
		q.push({root, GetSize(root->getPort(ID::Y))});
		while (!q.empty()) {
			auto [cur, width] = q.front();
			q.pop();
			if (!chain.insert(cur).second)
				continue;
			auto it = children_of.find(cur);
			if (it == children_of.end())
				continue;
			for (auto child : pool<Cell *>(it->second))
				if (lossy.at(child, width) < width) {
					it->second.erase(child);
					roots.push_back(child);
				} else {
					q.push({child, width - link_off.at(child)});
				}
		}
		return chain;
	}

	pool<SigBit> internal_bits(const pool<Cell *> &chain)
	{
		pool<SigBit> bits;
		for (auto cell : chain)
			for (auto bit : sigmap(cell->getPort(ID::Y)))
				bits.insert(bit);
		return bits;
	}

	bool overlaps(SigSpec sig, const pool<SigBit> &bits)
	{
		for (auto bit : sig)
			if (bits.count(bit))
				return true;
		return false;
	}

	bool feeds_subtracted_port(Cell *child, Cell *parent)
	{
		bool parent_subtracts;
		if (parent->type == ID($sub))
			parent_subtracts = true;
		else if (is_alu(parent))
			parent_subtracts = is_sub(parent);
		else
			return false;

		if (!parent_subtracts)
			return false;

		SigSpec child_y = sigmap(child->getPort(ID::Y));
		SigSpec parent_b = sigmap(parent->getPort(ID::B));
		for (auto bit : child_y)
			for (auto pbit : parent_b)
				if (bit == pbit)
					return true;
		return false;
	}

	// Negation flag and column of every cell in `chain`, walked down from the root.
	// Columns compose additively: a link at offset k inside a parent that itself sits
	// at column j puts its own operands at j + k.
	void propagate_chain_state(const pool<Cell *> &chain, Cell *root, const dict<Cell *, Cell *> &parent_of,
				   const dict<Cell *, int> &link_off, dict<Cell *, bool> &negated,
				   dict<Cell *, int> &offset_of)
	{
		negated[root] = false;
		offset_of[root] = 0;
		std::queue<Cell *> q;
		q.push(root);
		while (!q.empty()) {
			Cell *cur = q.front();
			q.pop();
			for (auto cell : chain) {
				if (!parent_of.count(cell) || parent_of.at(cell) != cur)
					continue;
				if (negated.count(cell))
					continue;
				negated[cell] = negated[cur] ^ feeds_subtracted_port(cell, cur);
				offset_of[cell] = offset_of[cur] + link_off.at(cell);
				q.push(cell);
			}
		}
	}

	// A run of a product's result bits read at `column`, the column of result bit 0
	struct Piece {
		int bit, len, column;
	};

	// Whether `pieces` read every bit `mul` can set exactly once each, at one column,
	// with nothing else reading the product, so the chain's tree can take it as rows.
	// The bits read must hold the whole product unless the rest lands at or above
	// the top of the `width`-bit sum.
	bool fusable(Cell *mul, std::vector<Piece> &pieces, const dict<SigBit, int> &reads, int width)
	{
		std::sort(pieces.begin(), pieces.end(), [](const Piece &a, const Piece &b) { return a.bit < b.bit; });
		int w = 0;
		for (auto &p : pieces) {
			if (p.bit != w || p.column != pieces[0].column)
				return false;
			w += p.len;
		}
		SigSpec y = sigmap(mul->getPort(ID::Y));
		for (int i = 0; i < GetSize(y); i++)
			if (fanout.count(y[i]) && fanout.at(y[i]) != (i < w ? 1 : 0))
				return false;
		for (int i = 0; i < w; i++)
			if (reads.at(y[i], 0) != 1)
				return false;
		uint64_t b = cell_bound(mul);
		return pieces[0].column + w >= width || (b != UINT64_MAX && (w >= 64 || (b >> w) == 0));
	}

	// The $mul by a constant driving `bit`
	Cell *const_mul(SigBit bit)
	{
		auto d = bit.wire ? bit_driver.find(bit) : bit_driver.end();
		if (d == bit_driver.end() || d->second->type != ID($mul))
			return nullptr;
		Cell *mul = d->second;
		return mul->getPort(ID::A).is_fully_const() || mul->getPort(ID::B).is_fully_const() ? mul : nullptr;
	}

	// -const-digits: x * c read only within the chain becomes one copy of x per nonzero
	// digit of c's non-adjacent form, at that digit's column and negated for a -1. The read
	// is the product's low bits, then copies of the top one; unless they reach the top of the
	// `width`-bit sum, x's range must prove they hold x * c exactly.
	bool take_digits(const SigSpec &sig, bool is_signed, bool neg, int offset, int width,
			 std::vector<Operand> &operands, std::vector<int> &neg_offsets, pool<Cell *> &chain_fused)
	{
		Cell *mul = sig.empty() ? nullptr : const_mul(sig[0]);
		if (!mul)
			return false;
		bool mul_signed = mul->getParam(ID::A_SIGNED).as_bool() && mul->getParam(ID::B_SIGNED).as_bool();
		SigSpec x = sigmap(mul->getPort(ID::A)), c = sigmap(mul->getPort(ID::B)), y = sigmap(mul->getPort(ID::Y));
		if (x.is_fully_const())
			std::swap(x, c);
		if (!c.is_fully_def() || x.is_fully_const() || GetSize(c) > 62)
			return false;
		int n = 0;
		while (n < GetSize(sig) && n < GetSize(y) && sig[n] == y[n])
			n++;
		if (n == 0)
			return false;
		for (int i = n; i < GetSize(sig); i++)
			if (sig[i] != y[n - 1])
				return false;
		for (int i = 0; i < GetSize(y); i++)
			if (fanout.count(y[i]) && fanout.at(y[i]) != (i < n ? 1 : 0))
				return false;

		int64_t v = 0;
		for (int i = GetSize(c) - 1; i >= 0; i--)
			v = 2 * v + (c[i] == State::S1);
		if (mul_signed && c[GetSize(c) - 1] == State::S1)
			v -= int64_t(1) << GetSize(c);
		if (v == 0)
			return false;
		if (offset + n < width) {
			bool sext = is_signed || GetSize(sig) > n;
			Range r = driven_range(x, mul_signed);
			if ((sext && !is_signed && offset + GetSize(sig) < width) || !r.known || magnitude_bits(r) + GetSize(c) > 120)
				return false;
			if (!fits({std::min(r.lo * v, r.hi * v), std::max(r.lo * v, r.hi * v), true}, n, sext))
				return false;
		}
		for (int k = 0; v != 0; k++, v >>= 1) {
			if (!(v & 1))
				continue;
			bool minus = (v & 3) == 3;
			v += minus ? 1 : -1;
			if (offset + k >= width)
				continue;
			operands.push_back({x, mul_signed, neg != minus, SigSpec(), false, offset + k});
			if (neg != minus)
				neg_offsets.push_back(offset + k);
		}
		chain_fused.insert(mul);
		return true;
	}

	std::vector<Operand> extract_chain_operands(const pool<Cell *> &chain, Cell *root, const dict<Cell *, Cell *> &parent_of,
						    const dict<Cell *, int> &link_off, std::vector<int> &neg_offsets,
						    pool<Cell *> &chain_fused)
	{
		pool<SigBit> chain_bits = internal_bits(chain);
		// A chain cell reading the root's result, shifted, takes it as an operand
		for (auto bit : sigmap(root->getPort(ID::Y)))
			chain_bits.erase(bit);
		int width = GetSize(root->getPort(ID::Y));
		// -fma-chains: unsigned product bits the chain reads, by product; the operands
		// holding them, split once it is known which products fuse; and how often each
		// bit is read, which a product taken as rows has to be read exactly once
		dict<Cell *, std::vector<Piece>> pieces;
		std::vector<int> held;
		dict<SigBit, int> reads;
		if (opt.fma_chains)
			for (auto cell : chain)
				for (auto name : {ID::A, ID::B})
					for (auto bit : sigmap(cell->getPort(name)))
						reads[bit]++;
		dict<Cell *, bool> negated;
		dict<Cell *, int> offset_of;
		propagate_chain_state(chain, root, parent_of, link_off, negated, offset_of);

		// Extract leaf operands
		std::vector<Operand> operands;
		// -const-digits: runs holding constant products' bits, cut at each product's
		// edges, and the pieces of each product the cuts give
		std::vector<std::pair<Operand, std::vector<std::pair<Operand, Cell *>>>> cut_runs;
		dict<Cell *, std::vector<Operand>> const_pieces;
		// Each product's output and its bits' positions, mapped once: a run can read a wide
		// product in as many pieces as it has bits
		dict<Cell *, std::pair<SigSpec, dict<SigBit, int>>> products;
		auto product = [&](Cell *mul) -> const std::pair<SigSpec, dict<SigBit, int>> & {
			auto it = products.find(mul);
			if (it != products.end())
				return it->second;
			auto &entry = products[mul];
			entry.first = sigmap(mul->getPort(ID::Y));
			for (int i = GetSize(entry.first) - 1; i >= 0; i--)
				entry.second[entry.first[i]] = i;
			return entry;
		};
		auto keep = [&](const Operand &op) {
			const SigSpec &sig = op.sig;
			bool is_signed = op.is_signed, neg = op.negate;
			int offset = op.offset;
			// Note where the unsigned product bits in a run land
			if (opt.fma_chains && !neg && !is_signed) {
				bool any = false;
				for (int i = 0; i < GetSize(sig);) {
					auto d = sig[i].wire ? bit_driver.find(sig[i]) : bit_driver.end();
					Cell *mul = d != bit_driver.end() && d->second->type == ID($mul) &&
							!d->second->getParam(ID::A_SIGNED).as_bool() &&
							!d->second->getParam(ID::B_SIGNED).as_bool() ? d->second : nullptr;
					if (!mul) {
						i++;
						continue;
					}
					const SigSpec &y = product(mul).first;
					int k = product(mul).second.at(sig[i]);
					int j = i + 1;
					while (j < GetSize(sig) && k + j - i < GetSize(y) && sig[j] == y[k + j - i])
						j++;
					pieces[mul].push_back({k, j - i, offset + i - k});
					i = j;
					any = true;
				}
				if (any)
					held.push_back(GetSize(operands));
			}
			operands.push_back(op);
			if (neg)
				neg_offsets.push_back(offset);
		};

		for (auto cell : chain) {
			bool cell_neg = negated.count(cell) ? negated[cell] : false;
			int base = offset_of.count(cell) ? offset_of.at(cell) : 0;
			bool b_sub = (cell->type == ID($sub)) || (is_alu(cell) && is_sub(cell));

			for (auto name : {ID::A, ID::B}) {
				SigSpec port = sigmap(cell->getPort(name));
				bool port_signed = cell->getParam(name == ID::A ? ID::A_SIGNED : ID::B_SIGNED).as_bool();
				bool neg = cell_neg ^ (name == ID::B && b_sub);
				auto take = [&](SigSpec sig, bool is_signed, int offset) {
					// The zero a negation subtracts from adds nothing, so it takes no row
					if (name == ID::A && negs.count(cell->name) && sig.is_fully_zero())
						return;
					// Constant-zero low bits only scale the operand, and
					// -(v << k) == (-v) << k, so move them into the column
					// either way. A product added at a bit offset reaches the
					// sum in exactly that shape.
					while (opt.bit_offsets && GetSize(sig) > 1 && sig[0] == State::S0) {
						sig.remove(0, 1);
						offset++;
					}
					Operand op = {sig, is_signed, neg, SigSpec(), false, offset};
					std::vector<std::pair<Operand, Cell *>> cuts;
					bool any = false;
					for (int i = 0; opt.const_digits && i < GetSize(sig);) {
						Cell *mul = const_mul(sig[i]);
						int j = i + 1;
						if (mul) {
							const SigSpec &y = product(mul).first;
							int k = product(mul).second.at(sig[i]);
							while (j < GetSize(sig) && k + j - i < GetSize(y) && sig[j] == y[k + j - i])
								j++;
							while (j < GetSize(sig) && sig[j] == sig[j - 1])
								j++;
						} else
							while (j < GetSize(sig) && !const_mul(sig[j]))
								j++;
						cuts.push_back({{sig.extract(i, j - i), is_signed && j == GetSize(sig), neg, SigSpec(), false, offset + i}, mul});
						any |= mul != nullptr;
						i = j;
					}
					if (!any) {
						keep(op);
						return;
					}
					for (auto &[piece, mul] : cuts)
						if (mul)
							const_pieces[mul].push_back(piece);
					cut_runs.push_back({op, cuts});
				};

				// A signed port extends from its own MSB, so its runs are not
				// independent columns; the link rules keep such a port either
				// whole or entirely covered by one link. Under -signed-links the
				// link may also top it, carrying the sign through its own operands
				// and leaving the runs below it to read unsigned.
				if (port_signed || !opt.bit_offsets) {
					bool linked = overlaps(port, chain_bits);
					if (!linked)
						take(port, port_signed, base);
					if (!linked || !(port_signed && opt.bit_offsets && opt.signed_links))
						continue;
				}

				// Split the port into maximal runs of bits no chain cell drives.
				// The runs a chain cell does drive are links, already accounted
				// for by the cells they come from, so a port mixing a link with
				// leaf bits contributes only the leaf runs beside it.
				for (int i = 0; i < GetSize(port);) {
					if (chain_bits.count(port[i])) {
						i++;
						continue;
					}
					int j = i + 1;
					while (j < GetSize(port) && !chain_bits.count(port[j]))
						j++;
					// The zeros a signed port shifts its link up by add nothing
					if (!port_signed || !port.extract(i, j - i).is_fully_zero())
						take(port.extract(i, j - i), false, base + i);
					i = j;
				}
			}
		}

		// A balanced tree passes a product's low bits up a level, so the chain can read it in
		// pieces. Rejoined at one column, low pieces read exactly, they expand as one read; a
		// run left with no product expanded stays whole.
		pool<Cell *> expanded;
		for (auto &[mul, ps] : const_pieces) {
			const SigSpec &y = product(mul).first;
			const dict<SigBit, int> &pos = product(mul).second;
			SigSpec whole;
			auto at = [&](const Operand &op) { return pos.at(op.sig[0]); };
			std::sort(ps.begin(), ps.end(), [&](const Operand &l, const Operand &r) { return at(l) < at(r); });
			bool ok = true;
			for (int i = 0; ok && i < GetSize(ps); i++) {
				const Operand &op = ps[i];
				int a = at(op);
				ok = a == GetSize(whole) && op.negate == ps[0].negate && op.offset - a == ps[0].offset &&
				     (i == GetSize(ps) - 1 || (!op.is_signed && a + GetSize(op.sig) <= GetSize(y) &&
							       op.sig == y.extract(a, GetSize(op.sig))));
				whole.append(op.sig);
			}
			if (ok && take_digits(whole, ps.back().is_signed, ps[0].negate, ps[0].offset, width, operands, neg_offsets,
					      chain_fused))
				expanded.insert(mul);
		}
		for (auto &[run, cuts] : cut_runs) {
			bool any = false;
			for (auto &cut : cuts)
				any |= expanded.count(cut.second) > 0;
			if (!any)
				keep(run);
			for (auto &[piece, mul] : cuts)
				if (any && !expanded.count(mul))
					keep(piece);
		}

		// A product read whole enters as its partial-product rows, on the narrower
		// factor's bits, and leaves the runs it was read in; a run otherwise stays whole.
		// That only shortens the sum for a product arriving after everything else it
		// adds: otherwise the later operand still sets the depth and the rows cost area.
		pool<SigBit> taken;
		for (auto &[mul, ps] : pieces)
			if (fusable(mul, ps, reads, width))
				for (auto bit : sigmap(mul->getPort(ID::Y)))
					taken.insert(bit);
		int rest = 0;
		for (auto &op : operands) {
			SigSpec bits;
			for (auto bit : sigmap(op.sig))
				if (!taken.count(bit))
					bits.append(bit);
			rest = std::max(rest, arrival(bits));
		}
		taken.clear();
		for (auto &[mul, ps] : pieces) {
			if (!fusable(mul, ps, reads, width) || arrival(mul->getPort(ID::Y)) <= rest)
				continue;
			SigSpec a = sigmap(mul->getPort(ID::A)), b = sigmap(mul->getPort(ID::B));
			if (GetSize(a) > GetSize(b))
				std::swap(a, b);
			operands.push_back({a, false, false, b, false, ps[0].column});
			chain_fused.insert(mul);
			for (auto bit : sigmap(mul->getPort(ID::Y)))
				taken.insert(bit);
		}
		for (int h = GetSize(held) - 1; h >= 0; h--) {
			Operand op = operands[held[h]];
			if (!overlaps(op.sig, taken))
				continue;
			// The bits between fused products sum to the same at their own columns
			std::vector<Operand> rest;
			for (int i = 0; i < GetSize(op.sig);) {
				int j = i;
				while (j < GetSize(op.sig) && !taken.count(op.sig[j]))
					j++;
				if (j > i)
					rest.push_back({op.sig.extract(i, j - i), false, false, SigSpec(), false, op.offset + i});
				while (j < GetSize(op.sig) && taken.count(op.sig[j]))
					j++;
				i = j;
			}
			operands.erase(operands.begin() + held[h]);
			operands.insert(operands.begin() + held[h], rest.begin(), rest.end());
		}
		return operands;
	}

	bool extract_macc_operands(Cell *cell, std::vector<Operand> &operands, std::vector<int> &neg_offsets)
	{
		Macc macc(cell);

		for (auto &term : macc.terms) {
			if (GetSize(term.in_b) != 0) {
				if (!opt.fma_fusion)
					return false;

				// Preserve term as a multiplicative operand which is expanded into partial products
				Operand op;
				op.sig = term.in_a;
				op.is_signed = term.is_signed;
				op.negate = term.do_subtract;
				op.factor_b = term.in_b;
				op.factor_b_signed = term.is_signed;
				operands.push_back(op);
				continue;
			}
			operands.push_back({term.in_a, term.is_signed, term.do_subtract, SigSpec(), false, 0});
			if (term.do_subtract)
				neg_offsets.push_back(0);
		}
		return true;
	}

	// An operand at column k contributes value << k, i.e. its bits sit that far up
	static SigSpec scale(const SigSpec &sig, int offset)
	{
		if (offset == 0)
			return sig;
		SigSpec scaled(State::S0, offset);
		scaled.append(sig);
		return scaled;
	}

	// Two's complement of an operand at column k is ~value plus 2**k, so the
	// correction row is the sum of those bits rather than a count of negated operands.
	// -sext-const subtracts 2**k for each sign bit at column k as well.
	static SigSpec correction(const std::vector<int> &plus, const std::vector<int> &minus, int width)
	{
		std::vector<State> bits(width, State::S0);
		for (int offset : plus)
			for (int i = offset; i < width; i++) {
				bool carry = (bits[i] == State::S1);
				bits[i] = carry ? State::S0 : State::S1;
				if (!carry)
					break;
			}
		for (int offset : minus)
			for (int i = offset; i < width; i++) {
				bool borrow = (bits[i] == State::S0);
				bits[i] = borrow ? State::S1 : State::S0;
				if (!borrow)
					break;
			}
		return SigSpec(Const(bits));
	}

	std::vector<CompressorTree::DepthSig> build_operand_pool(Cell *cell, std::vector<Operand> &operands, int width, std::vector<int> &neg_offsets)
	{
		// Expand operands into a flat list of signals for reduction
		std::vector<CompressorTree::DepthSig> pool;
		pool.reserve(operands.size() * 2);
		// -fma-chains: unsigned product rows as the columns they cover, packed below
		struct Row {
			int lo;
			SigSpec bits;
			int depth;
		};
		std::vector<Row> rows;
		IdString cell_name = cell->name;

		// -sext-const: a signed w-bit x is x with its MSB inverted, read unsigned, less
		// 2**(w-1). Those constants share the correction row instead of each operand
		// copying its sign bit up every column, which pays once two would extend or a
		// correction row is due anyway.
		auto extends = [&](const Operand &op) {
			return GetSize(op.factor_b) == 0 && op.is_signed && GetSize(op.sig) > 0 && GetSize(op.sig) < width - op.offset;
		};
		int extending = opt.sext_const ? std::count_if(operands.begin(), operands.end(), extends) : 0;
		// A negated product adds its correction below, so it counts as one already due
		bool corrected = !neg_offsets.empty() || std::any_of(operands.begin(), operands.end(), [&](const Operand &op) {
					 return GetSize(op.factor_b) && op.negate && op.offset < width;
				 });
		bool sext_const = extending >= (corrected ? 1 : 2);
		std::vector<int> sign_offsets;

		for (auto &op : operands) {
			// Columns the operand can still reach; one based at or above the result
			// MSB contributes nothing, and its negation correction cancels too
			int body = width - op.offset;
			if (body <= 0)
				continue;

			if (sext_const && extends(op)) {
				// ~sext(x) is sext(~x), so a negated operand inverts all but the MSB
				int w = GetSize(op.sig);
				SigSpec low = op.sig.extract(0, w - 1), msb = op.sig.extract(w - 1);
				if (op.negate && w > 1)
					low = module->Not(NEW_ID2_SUFFIX("not"), low); // SILIMATE: Improve the naming
				else if (!op.negate)
					msb = module->Not(NEW_ID2_SUFFIX("not"), msb); // SILIMATE: Improve the naming
				low.append(msb);
				pool.push_back({scale(low, op.offset), arrival(op.sig) + 1});
				sign_offsets.push_back(op.offset + w - 1);
				continue;
			}

			if (GetSize(op.factor_b) == 0) {
				// Additive operand
				int depth = arrival(op.sig);
				op.sig.extend_u0(body, op.is_signed);
				if (op.negate) {
					op.sig = module->Not(NEW_ID2_SUFFIX("not"), op.sig); // SILIMATE: Improve the naming
					depth++;
				}
				pool.push_back({scale(op.sig, op.offset), depth});
			} else {
				// Multiplicative operand: every row is one AND past both factors
				int depth = std::max(arrival(op.sig), arrival(op.factor_b)) + 1;
				if (opt.fma_chains && !op.is_signed && !op.factor_b_signed && !op.negate) {
					for (int i = 0; i < GetSize(op.sig) && i < body; i++) {
						int len = std::min(GetSize(op.factor_b), body - i);
						SigSpec bits = module->addWire(NEW_ID3_SUFFIX("pp"), len);
						module->addAnd(NEW_ID3_SUFFIX("pp_and"), op.factor_b.extract(0, len), SigSpec(op.sig[i], len), bits);
						rows.push_back({op.offset + i, bits, depth});
					}
					continue;
				}
				auto pps = CompressorTree::generate_partial_products(module, op.sig, op.factor_b, op.is_signed, op.factor_b_signed, body, cell->name); // SILIMATE: Improve the naming

				if (!op.negate) {
					for (auto &pp : pps)
						pool.push_back({scale(pp.sig, op.offset), depth});
					continue;
				}

				auto [pa, pb] = CompressorTree::reduce_scheduled(module, pps, body, opt.strategy, cell->name, nullptr, nullptr, opt.cell_fa); // SILIMATE: Improve the naming
				SigSpec p = module->addWire(NEW_ID2_SUFFIX("prod"), body); // SILIMATE: Improve the naming
				module->addAdd(NEW_ID2_SUFFIX("add"), pa, pb, p, false); // SILIMATE: Improve the naming
				SigSpec np = module->addWire(NEW_ID2_SUFFIX("nprod"), body); // SILIMATE: Improve the naming
				module->addNot(NEW_ID2_SUFFIX("not"), p, np); // SILIMATE: Improve the naming
				// Its own rows, the adder above, and the inverter
				pool.push_back({scale(np, op.offset), depth + 2 * tree_levels(GetSize(pps)) + adder_levels(body) + 1});
				neg_offsets.push_back(op.offset);
			}
		}

		// Rows that share no column and arrive within a compressor of each other are
		// one row: a hand-split multiply's tiles otherwise each take a row of their
		// own, which the tree pays for in levels the full product would not need
		std::sort(rows.begin(), rows.end(), [](const Row &a, const Row &b) { return a.depth != b.depth ? a.depth < b.depth : a.lo < b.lo; });
		// Rows come in arrival order, so a line's first row is its earliest
		struct Line {
			std::vector<SigBit> bits;
			int first, last;
		};
		std::vector<Line> lines;
		for (auto &r : rows) {
			auto fits = [&](const Line &line) {
				if (r.depth - line.first >= CompressorTree::FA_GATE_DEPTH)
					return false;
				for (int i = 0; i < GetSize(r.bits); i++)
					if (line.bits[r.lo + i] != State::S0)
						return false;
				return true;
			};
			auto line = std::find_if(lines.begin(), lines.end(), fits);
			if (line == lines.end())
				line = lines.insert(lines.end(), {std::vector<SigBit>(width, State::S0), r.depth, r.depth});
			for (int i = 0; i < GetSize(r.bits); i++)
				line->bits[r.lo + i] = r.bits[i];
			line->last = r.depth;
		}
		for (auto &line : lines)
			pool.push_back({SigSpec(line.bits), line.last});

		if (!neg_offsets.empty() || !sign_offsets.empty())
			pool.push_back({correction(neg_offsets, sign_offsets, width), 0});

		rebase_depths(pool);
		return pool;
	}

	// Turn arrival estimates into levels the tree can act on. Both sides count gate
	// delays, so the origin moves to the earliest operand, and operands within a
	// compressor of each other share a level: the tree cannot separate them by less
	// than that, and doing so only fragments its groupings for a difference the
	// estimate cannot resolve anyway.
	//
	// Three operands reduce in one level whatever their arrivals, so scheduling
	// them can only reorder one compressor's ports. Bit-level detail decides that
	// -- an operand zero in a column degenerates the compressor there -- and a
	// word-level arrival estimate does not see it, so leave those pools alone.
	void rebase_depths(std::vector<CompressorTree::DepthSig> &pool)
	{
		if (!opt.schedule_arrival || GetSize(pool) <= 3) {
			for (auto &e : pool)
				e.depth = 0;
			return;
		}

		std::vector<int> sorted;
		for (auto &e : pool)
			sorted.push_back(e.depth);
		std::sort(sorted.begin(), sorted.end());

		// Collapse each run of near-equal arrivals onto the earliest of that run
		dict<int, int> level;
		int start = sorted.front();
		for (int d : sorted) {
			if (d - start >= CompressorTree::FA_GATE_DEPTH)
				start = d;
			level[d] = start - sorted.front();
		}
		for (auto &e : pool)
			e.depth = level.at(e.depth);
	}

	// SILIMATE: whether a bit comes out of a word-level multiplier, directly or through a select arm
	bool from_product(SigBit bit)
	{
		auto is_product = [&](SigBit b) {
			auto d = bit_driver.find(sigmap(b));
			return d != bit_driver.end() && d->second->type.in(ID($mul), ID($macc), ID($macc_v2));
		};
		if (is_product(bit))
			return true;
		auto d = bit_driver.find(sigmap(bit));
		if (d == bit_driver.end() || !d->second->type.in(ID($mux), ID($pmux)))
			return false;
		// Only the arm bits at this bit's position, in A and in every slice of B
		SigSpec y = sigmap(d->second->getPort(ID::Y)), arm_a = d->second->getPort(ID::A), arm_b = d->second->getPort(ID::B);
		int width = GetSize(y);
		for (int i = 0; i < width; i++) {
			if (y[i] != sigmap(bit))
				continue;
			if (is_product(arm_a[i]))
				return true;
			for (int j = i; j < GetSize(arm_b); j += width)
				if (is_product(arm_b[j]))
					return true;
		}
		return false;
	}

	// SILIMATE: an inverting-gate prefix adder gives every input full log depth, which suits
	// inputs that arrive together. A late product whose upper bits reach a or b untouched,
	// within a compressor level of the tree's outputs, does better on the AND/OR network
	// the mapper reshapes, with its shorter carry path from the top columns.
	bool late_product_bypass(const SigSpec &a, const SigSpec &b, const dict<SigBit, int> &leaf, int earliest, int final_depth)
	{
		int bar = std::max(earliest + final_depth - CompressorTree::FA_GATE_DEPTH, earliest + CompressorTree::FA_GATE_DEPTH);
		for (int i = 0; i < GetSize(a); i++)
			for (auto bit : {a[i], b[i]}) {
				auto it = leaf.find(bit);
				if (it != leaf.end() && it->second >= bar && from_product(bit))
					return true;
			}
		return false;
	}

	void emit_tree(Cell *cell, std::vector<Operand> &operands, SigSpec result_y, std::vector<int> &neg_offsets)
	{
		int width = GetSize(result_y);
		// SILIMATE: -final prefix-cmos needs the earliest operand's arrival and that of every
		// bit handed to the tree
		bool cmos = opt.final_mode == CompressorTree::FinalMode::PREFIX_CMOS;
		int earliest = -1;
		if (cmos)
			for (auto &op : operands) {
				int d = GetSize(op.factor_b) ? std::max(arrival(op.sig), arrival(op.factor_b)) + 1 : arrival(op.sig);
				earliest = earliest < 0 ? d : std::min(earliest, d);
			}
		auto pool = build_operand_pool(cell, operands, width, neg_offsets);
		dict<SigBit, int> leaf;
		if (cmos)
			for (auto &e : pool)
				for (auto bit : e.sig)
					if (bit.wire)
						leaf[bit] = arrival(bit);
		int final_depth = 0;
		auto [a, b] = CompressorTree::reduce_scheduled(module, std::move(pool), width, opt.strategy, cell->name, nullptr, &final_depth, opt.cell_fa); // SILIMATE: Improve the naming
		auto final_choice = CompressorTree::pick_final_adder(width, final_depth, opt.final_mode);
		if (cmos) {
			if (late_product_bypass(a, b, leaf, std::max(earliest, 0), final_depth)) {
				final_choice = CompressorTree::FinalAdder::PARALLEL_PREFIX;
				prefix_kept++;
			} else {
				prefix_cmos++;
			}
		}
		CompressorTree::emit_final_adder(module, a, b, result_y, final_choice, cell->name); // SILIMATE: Improve the naming
	}

	void process_chains()
	{
		pool<Cell *> candidates;
		for (auto cell : addsub)
			candidates.insert(cell);
		for (auto cell : alu)
			if (is_chainable(cell))
				candidates.insert(cell);

		if (candidates.empty())
			return;

		dict<Cell *, int> link_off;
		auto parent_of = find_parents(candidates, link_off);
		auto [children_of, has_parent] = invert_parent_map(parent_of);

		std::vector<Cell *> roots;
		for (auto cell : candidates)
			if (!has_parent.count(cell))
				roots.push_back(cell);

		// -neg-links: a negation whose chain is refused leaves the sum it negates to reduce
		// on its own, as it would have without the flag
		auto refuse = [&](Cell *root) {
			if (negs.count(root->name) && children_of.count(root))
				for (auto child : children_of.at(root))
					roots.push_back(child);
		};

		pool<Cell *> to_remove;
		for (int i = 0; i < GetSize(roots); i++) {
			Cell *root = roots[i];
			if (to_remove.count(root))
				continue;

			if (GetSize(root->getPort(ID::Y)) < opt.min_width) {
				refuse(root);
				continue;
			}

			pool<Cell *> chain = collect_chain(root, children_of, link_off, roots);
			if (chain.size() < 2)
				continue;

			// Products taken as rows are only gone once the tree replacing them is built
			std::vector<int> neg_offsets;
			pool<Cell *> chain_fused;
			auto operands = extract_chain_operands(chain, root, parent_of, link_off, neg_offsets, chain_fused);
			if (operands.size() < 3 && chain_fused.empty()) {
				refuse(root);
				continue;
			}

			// -signed-links: a sum that can go negative, read into a wider result, carries
			// its sign through every column above the bits its operands need. It reduces
			// at that width instead, and its MSB extends it; -min-width then judges the
			// adder the tree actually replaces.
			SigSpec y = root->getPort(ID::Y);
			int w = GetSize(y);
			if (opt.signed_links) {
				Range r = operands_range(operands);
				for (int n = 1; r.known && r.lo < 0 && n < w; n++)
					if (fits(r, n, true)) {
						w = n;
						break;
					}
				if (w < opt.min_width) {
					refuse(root);
					continue;
				}
			}

			// Only -bit-offsets can put an operand above the result LSB, so this
			// counts what the flag actually recovered on this chain
			int weighted = 0;
			for (auto &op : operands)
				if (op.offset != 0)
					weighted++;
			if (weighted)
				log("Reduced %d weighted operand(s) into the tree at %s.\n", weighted, root);
			int sext = 0;
			for (auto c : chain)
				if (sext_linked.count(c))
					sext++;
			if (sext)
				log("Chained %d sign-extended difference(s) into the tree at %s.\n", sext, root);

			for (auto c : chain)
				to_remove.insert(c);

			if (w < GetSize(y)) {
				module->connect(y.extract_end(w), SigSpec(y[w - 1], GetSize(y) - w));
				y = y.extract(0, w);
				narrowed++;
			}
			std::vector<Cell *> replaced(chain.begin(), chain.end()); // SILIMATE: the tree keeps their provenance
			replaced.insert(replaced.end(), chain_fused.begin(), chain_fused.end());
			SrcScope src_scope(module, replaced);
			emit_tree(root, operands, y, neg_offsets);
			for (auto mul : chain_fused)
				fused.insert(mul);
		}

		if (!fused.empty())
			log("Expanded %d product(s) into the trees of the chains reading them.\n", GetSize(fused));
		if (narrowed)
			log("Narrowed %d tree(s) to the width their operands' sum needs.\n", narrowed);
		for (auto cell : fused)
			to_remove.insert(cell);
		for (auto cell : to_remove)
			module->remove(cell);
	}

	void process_maccs()
	{
		pool<Cell *> to_remove;
		for (auto cell : macc) {
			if (GetSize(cell->getPort(ID::Y)) < opt.min_width)
				continue;

			std::vector<Operand> operands;
			std::vector<int> neg_offsets;
			if (!extract_macc_operands(cell, operands, neg_offsets))
				continue;
			if (operands.size() < 1)
				continue;
			int mul_terms = 0;
			for (auto &op : operands)
				if (GetSize(op.factor_b) > 0)
					mul_terms++;
			bool has_mul = (mul_terms > 0);
			if (mul_terms == 1 && operands.size() == 1)
				continue;
			if (!has_mul && operands.size() < 3)
				continue;
			SrcScope src_scope(module, {cell}); // SILIMATE: the tree keeps its provenance
			emit_tree(cell, operands, cell->getPort(ID::Y), neg_offsets);
			to_remove.insert(cell);
		}
		for (auto cell : to_remove)
			module->remove(cell);
}

	void run()
	{
		if (addsub.empty() && alu.empty() && macc.empty())
			return;

		process_chains();
		process_maccs();
	}
};

// SILIMATE: move a shifted sum into its readers, keeping just the carry across the cut.
struct ShiftedSums {
	struct Origin {
		Cell *producer, *instance;
		int offset;
	};
	struct Match {
		Cell *consumer;
		Origin src;
		SigSpec other;
	};

	dict<Module *, int> instances;
	std::vector<Match> matches;

	IdString dont_touch, preserve;

	bool keep(const RTLIL::AttrObject *obj) const
	{
		return obj->get_bool_attribute(ID::keep) || obj->get_bool_attribute(ID::keep_hierarchy) ||
		       obj->get_bool_attribute(ID::keep_boundary) || obj->get_bool_attribute(dont_touch) ||
		       obj->get_bool_attribute(preserve);
	}

	static bool is_signed(Cell *cell)
	{
		return cell->getParam(ID::A_SIGNED).as_bool() && cell->getParam(ID::B_SIGNED).as_bool();
	}

	void collect(Module *module, int min_width)
	{
		auto design = module->design;
		if (keep(module) || module->get_blackbox_attribute() || !module->processes.empty())
			return;
		std::vector<Cell *> adds;
		for (auto cell : module->selected_cells()) {
			if (cell->type != ID($add) || keep(cell))
				continue;
			int width = GetSize(cell->getPort(ID::Y));
			if (width >= std::max(8, min_width) && width <= 64)
				adds.push_back(cell);
		}
		if (adds.empty())
			return;

		SigMap sigmap(module);
		dict<SigBit, Origin> drivers;
		pool<Cell *> blocked;
		auto index = [&](Module *owner, Cell *instance, SigMap &map) {
			dict<SigBit, Origin> local;
			auto record = [&](dict<SigBit, Origin> &table, SigBit bit, Origin src) {
				if (!bit.wire)
					return;
				if (table.count(bit)) {
					blocked.insert(table.at(bit).producer);
					blocked.insert(src.producer);
				}
				table[bit] = src;
			};
			for (auto cell : owner->selected_cells()) {
				if (!cell->type.in(ID($add), ID($sub)) || keep(cell))
					continue;
				const auto &out = cell->getPort(ID::Y);
				if (GetSize(out) < 10 || GetSize(out) > 80)
					continue;
				auto y = map(out);
				for (int i = 0; i < GetSize(y); i++)
					record(local, y[i], {cell, instance, i});
			}
			if (!instance) {
				drivers.swap(local);
				return;
			}
			for (auto id : owner->ports) {
				auto port = owner->wire(id);
				if (!port->port_output || port->port_input || !instance->hasPort(id))
					continue;
				auto src = map(port), dst = sigmap(instance->getPort(id));
				if (GetSize(src) != GetSize(dst))
					continue;
				for (int i = 0; i < GetSize(src); i++)
					if (local.count(src[i]))
						record(drivers, dst[i], local.at(src[i]));
			}
			// A child-local reader would keep the original arithmetic alive.
			for (auto cell : owner->cells())
				for (auto &[port, sig] : cell->connections())
					if (cell->port_dir(port) != RTLIL::PD_OUTPUT)
						for (auto bit : map(sig))
							if (local.count(bit))
								blocked.insert(local.at(bit).producer);
			for (auto wire : owner->wires())
				if (keep(wire))
					for (auto bit : map(wire))
						if (local.count(bit))
							blocked.insert(local.at(bit).producer);
		};
		index(module, nullptr, sigmap);
		for (auto cell : module->selected_cells()) {
			auto child = design->module(cell->type);
			// Hierarchy can still rederive an unelaborated child and discard added ports.
			if (!child || child == module || instances.count(child) == 0 || instances.at(child) != 1 ||
			    !cell->parameters.empty() || module->get_bool_attribute(ID::cells_not_processed) ||
			    child->get_bool_attribute(ID::cells_not_processed) || !child->processes.empty() ||
			    child->get_blackbox_attribute() || child->get_bool_attribute(ID::top) || keep(cell) || keep(child))
				continue;
			SigMap map(child);
			index(child, cell, map);
		}
		if (drivers.empty())
			return;

		// Count distinct readers of just the candidate bits, including unselected cells.
		dict<Cell *, pool<Cell *>> readers;
		pool<SigBit> protected_bits;
		for (auto wire : module->wires()) {
			bool protect = keep(wire);
			if (wire->port_output || protect)
				for (auto bit : sigmap(wire)) {
					if (protect)
						protected_bits.insert(bit);
					if (drivers.count(bit))
						blocked.insert(drivers.at(bit).producer);
				}
		}
		for (auto cell : module->cells())
			for (auto &[port, sig] : cell->connections())
				if (cell->port_dir(port) != RTLIL::PD_OUTPUT)
					for (auto bit : sigmap(sig))
						if (drivers.count(bit)) {
							auto producer = drivers.at(bit).producer;
							if (blocked.count(producer))
								continue;
							auto &uses = readers[producer];
							uses.insert(cell);
							if (GetSize(uses) > 4)
								blocked.insert(producer);
						}

		dict<Cell *, std::vector<Match>> groups;
		for (auto cell : adds) {
			auto y = sigmap(cell->getPort(ID::Y));
			if (std::any_of(y.begin(), y.end(), [&](SigBit b) { return protected_bits.count(b); }))
				continue;
			int width = GetSize(y);
			for (auto port : {ID::B, ID::A}) {
				auto input = sigmap(cell->getPort(port));
				input.extend_u0(width, is_signed(cell));
				if (!drivers.count(input[0]))
					continue;
				auto src = drivers.at(input[0]);
				auto p = src.producer;
				int offset = src.offset, pw = GetSize(p->getPort(ID::Y));
				if (p == cell || blocked.count(p) || offset < 1 || offset > 16 || offset >= width)
					continue;
				// Leave single-reader upper slices to ordinary chain formation.
				if (GetSize(readers.at(p)) == 1 && offset + width >= pw)
					continue;
				// Repeated sign bits require enough headroom to rule out signed overflow.
				if (offset + width > pw && (!is_signed(p) ||
				    pw <= std::max(GetSize(p->getPort(ID::A)), GetSize(p->getPort(ID::B)))))
					continue;
				int i = 0;
				for (; i < width && drivers.count(input[i]); i++) {
					auto bit = drivers.at(input[i]);
					if (bit.producer != p || bit.instance != src.instance || bit.offset != std::min(offset + i, pw - 1))
						break;
				}
				if (i != width)
					continue;
				auto other = cell->getPort(port == ID::B ? ID::A : ID::B);
				other.extend_u0(width, is_signed(cell));
				auto rhs = sigmap(other);
				if (std::any_of(rhs.begin(), rhs.end(), [&](SigBit b) {
					    return drivers.count(b) && drivers.at(b).producer == p;
				    }))
					continue;
				groups[p].push_back({cell, src, other});
				break;
			}
		}
		for (auto &[p, group] : groups) {
			if (GetSize(readers.at(p)) != GetSize(group))
				continue;
			pool<int> offsets;
			for (auto &match : group)
				offsets.insert(match.src.offset);
			if (GetSize(offsets) <= 2)
				matches.insert(matches.end(), group.begin(), group.end());
		}
	}

	void run(Design *design, int min_width)
	{
		dont_touch = design->twines().add("\\dont_touch");
		preserve = design->twines().add("\\preserve");
		// Only change module interfaces when the entire hierarchy is selected.
		if (design->full_selection())
			for (auto module : design->modules())
				for (auto cell : module->cells())
					if (auto child = design->module(cell->type))
						instances[child]++;
		for (auto module : design->selected_modules())
			collect(module, min_width);

		// Do not bypass a reader we are already rewriting as part of an upstream group.
		pool<Cell *> rewritten;
		for (auto &match : matches)
			rewritten.insert(match.consumer);
		int fused = 0;
		dict<std::pair<Cell *, IdString>, SigSpec> exports;
		dict<std::pair<Cell *, int>, SigBit> carries;
		for (auto &match : matches) {
			auto [p, instance, offset] = match.src;
			if (rewritten.count(p))
				continue;
			auto cell = match.consumer;
			auto module = cell->module;
			SrcScope src_scope(module, {p, cell});
			int width = GetSize(match.other);
			auto expose = [&](IdString port) {
				auto sig = p->getPort(port);
				if (!instance)
					return sig;
				auto key = std::make_pair(p, port);
				if (!exports.count(key)) {
					auto child = p->module;
					if (GetSize(sig) > GetSize(p->getPort(ID::Y)))
						sig = sig.extract(0, GetSize(p->getPort(ID::Y)));
					auto id = child->uniquify(RTLIL::escape_id("shifted_sum_" + std::to_string(GetSize(exports))));
					auto wire = child->addWire(id, GetSize(sig));
					wire->port_output = true;
					wire->port_id = GetSize(child->ports) + 1;
					child->ports.push_back(id);
					child->connect(wire, sig);
					auto net = module->addWire(NEW_ID, GetSize(sig));
					instance->setPort(id, net);
					exports[key] = net;
				}
				return exports.at(key);
			};
			auto a = expose(ID::A), b = expose(ID::B);
			a.extend_u0(offset + width, is_signed(p));
			b.extend_u0(offset + width, is_signed(p));
			bool sub = p->type == ID($sub);
			if (sub)
				b = module->Not(NEW_ID, b);
			auto key = std::make_pair(p, offset);
			if (!carries.count(key)) {
				auto x = a.extract(0, offset), y = b.extract(0, offset);
				// For subtraction 2*x+1 + 2*~y+1 supplies the two's-complement carry-in.
				if (sub) {
					x = SigSpec({x, State::S1});
					y = SigSpec({y, State::S1});
				}
				x.append(State::S0);
				y.append(State::S0);
				auto low = module->Add(NEW_ID, x, y);
				carries[key] = low[GetSize(low) - 1];
			}
			auto carry = module->addWire(NEW_ID, width), sum = module->addWire(NEW_ID, width);
			module->addFa(NEW_ID, match.other, a.extract(offset, width), b.extract(offset, width), carry, sum);
			SigSpec row(carries.at(key));
			row.append(SigSpec(carry).extract(0, width - 1));
			cell->setPort(ID::A, sum);
			cell->setPort(ID::B, row);
			cell->setParam(ID::A_SIGNED, 0);
			cell->setParam(ID::B_SIGNED, 0);
			cell->fixup_parameters();
			fused++;
		}
		log("Fused %d shifted sum slices using %d low carries.\n", fused, GetSize(carries));
	}
};

struct ArithTreePass : public Pass {
	ArithTreePass() : Pass("arith_tree", "convert add/sub/macc/alu chains to carry-save adder trees") {}

	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    arith_tree [options] [selection]\n");
		log("\n");
		log("This pass replaces chains of $add/$sub cells, $alu cells (with constant\n");
		log("BI/CI), and $macc/$macc_v2 cells with carry-save adder trees \n");
		log("using $fa cells and a single final adder.\n");
		log("\n");
		log("    -strategy <fa|42>\n");
		log("        Compressor strategy. 'fa' uses only 3:2 full-adder groupings\n");
		log("        '42' (the default) prefers 4:2 compressor groupings, with\n");
		log("        fallback to 3:2 compressors for residuals\n");
		log("\n");
		log("    -final <auto|ripple|prefix|prefix-cmos>\n");
		log("        Selects the architecture used for the final two-vector add.\n");
		log("        'prefix' builds a Kogge-Stone adder of AND/OR/XOR gates;\n");
		log("        'prefix-cmos' builds the same prefix graph from inverting gates\n");
		log("        ($_NAND_/$_NOR_ and $_AOI3_/$_OAI3_ of alternating polarity), one\n");
		log("        gate per prefix level, for flows whose mapper would otherwise\n");
		log("        trade those levels away for area. An adder that a late product\n");
		log("        reaches past the tree (its upper bits arriving untouched, about\n");
		log("        as late as the tree's own outputs) keeps the AND/OR network.\n");
		log("\n");
		log("    -no-fma\n");
		log("        Disable fused multiply-add expansion in $macc cells\n");
		log("\n");
		log("    -fma-chains\n");
		log("        Also expand an unsigned $mul whose only reader is an add chain into\n");
		log("        partial products in that chain's tree, as FMA fusion does for $macc.\n");
		log("        The product then crosses one tree and one final adder instead of\n");
		log("        its own and the chain's.\n");
		log("\n");
		log("    -schedule\n");
		log("        Enter each operand at the level its own logic arrives, estimated\n");
		log("        from the depth of the network driving it, instead of feeding them\n");
		log("        all in at level 0. A late operand is then held back and crosses\n");
		log("        one compressor level instead of all of them; a product feeding a\n");
		log("        sum of products is the usual case. Off by default because it\n");
		log("        reorders operands on designs where the arrivals are already even.\n");
		log("\n");
		log("    -bit-offsets\n");
		log("        Place each link and leaf operand at the column it enters the sum\n");
		log("        at, instead of requiring all of them to start at the result LSB.\n");
		log("        Sums of terms weighted by different powers of two -- hand-split\n");
		log("        partial products, or any add tree a significant-width narrowing\n");
		log("        has rewritten into windowed slices -- then reduce as one tree\n");
		log("        with one final adder, where otherwise every weighted term ends\n");
		log("        a chain and keeps its own carry-propagate adder. Off by default\n");
		log("        because it admits chains across links the plain reading refuses.\n");
		log("\n");
		log("    -sext-links\n");
		log("        With -bit-offsets, also chain an unsigned difference that its\n");
		log("        consumer sign-extends by copying its MSB, which is how wreduce\n");
		log("        leaves a - b narrowed under a wider sum. Such a link is exact read\n");
		log("        as signed when its result is wider than both operands, so a - b + c\n");
		log("        reduces as one tree instead of two carry-propagate adders.\n");
		log("\n");
		log("    -signed-links\n");
		log("        Also chain a signed sum or difference into a consumer that reads it\n");
		log("        as signed: as a whole signed port, from the top of one (with\n");
		log("        -bit-offsets), or sign-extended by copies of its MSB (with\n");
		log("        -bit-offsets -sext-links). The link must hold its exact result,\n");
		log("        judged from its operands' value ranges, so the consumer's sign\n");
		log("        extension matches the wider sum replacing it.\n");
		log("        Low bits rejoined below a signed adder are followed up the chain to\n");
		log("        its root. A tree whose operands hold its sum, which can go negative,\n");
		log("        in fewer bits than the root's result reduces only those columns and\n");
		log("        sign-extends the rest, and -min-width judges that width. Without it,\n");
		log("        every signed adder narrower than its consumer ends a chain and keeps\n");
		log("        its own carry-propagate adder.\n");
		log("\n");
		log("    -neg-links\n");
		log("        Also chain a $neg as the difference 0 - A, under the same rules as a\n");
		log("        $sub. Signed digits written as -(x << k) then reduce as one tree, as\n");
		log("        the same digits written as subtractions do. A $neg that joins no\n");
		log("        tree stays a $neg.\n");
		log("\n");
		log("    -sext-const\n");
		log("        Add a signed operand narrower than the sum as its bits with the MSB\n");
		log("        inverted, and fold the -2**(MSB column) that leaves into the constant\n");
		log("        correction row, instead of copying its sign bit into every column\n");
		log("        above. Applies when at least two operands would sign-extend, or one\n");
		log("        would and the tree already has a correction row.\n");
		log("\n");
		log("    -const-digits\n");
		log("        Take a $mul by a constant that only a chain reads as one shifted copy\n");
		log("        of its other factor per nonzero digit of the constant's signed-digit\n");
		log("        (non-adjacent) form, negated for a -1 digit. The product then joins\n");
		log("        the chain's tree instead of keeping its own multiplier and final\n");
		log("        adder. Pair it with -sext-const for signed factors.\n");
		log("\n");
		log("    -fuse-shifted-sums\n");
		log("        Fold contiguous shifted slices of an add or subtract into 8-64 bit\n");
		log("        adders, sharing low carries across up to four readers and two shifts.\n");
		log("        Run after proc and hierarchy. With full selection, operands can\n");
		log("        cross a unique child instance. Use opt_hier and opt_clean afterwards\n");
		log("        to remove unused child outputs. The rewritten $add stays available\n");
		log("        for chain formation. Only chains lowered into trees use -final.\n");
		log("        Discarding unused bits can reduce X propagation.\n");
		log("\n");
		log("    -cell-fa\n");
		log("        Schedule the tree at the depths of a cell library's full adder,\n");
		log("        whose carry is one gate from any input and whose sum is two gates\n");
		log("        from A or B and one from C, instead of the gate network $fa lowers\n");
		log("        to, whose carry is the later output. Early carries then compress\n");
		log("        again while their sums are still in flight, and late sums take C.\n");
		log("\n");
		log("    -min-width <n>\n");
		log("        Skip chains and $macc cells whose result is narrower than <n>\n");
		log("        bits (default 0, i.e. no limit). A compressor level costs about\n");
		log("        the same depth at any width, so compression only pays when it\n");
		log("        removes a wide carry-propagate adder; below that the plain chain\n");
		log("        (or 'opt_balance_tree') wins. Prefer this over restricting the\n");
		log("        selection: this pass indexes every cell in a selected module, so\n");
		log("        a cell-level selection only gates which modules run, and one wide\n");
		log("        adder anywhere would otherwise pull in all the narrow chains too.\n");
		log("\n");
		log("The default behaviour delivers 4:2 compression, FMA fusion, and a\n");
		log("final standard adder\n");
		log("\n");
	}

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Executing ARITH_TREE pass.\n");

		ArithTreeOptions opt;
		bool fuse_shifted_sums = false;

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			const std::string &arg = args[argidx];
			if (arg == "-strategy" && argidx + 1 < args.size()) {
				const std::string &v = args[++argidx];
				if (v == "fa") { opt.strategy = CompressorTree::Strategy::FA_ONLY; }
				else if (v == "42") { opt.strategy = CompressorTree::Strategy::PREFER_42; }
				else { log_cmd_error("arith_tree: unknown -strategy '%s'\n", v); }
				continue;
			}
			if (arg == "-final" && argidx + 1 < args.size()) {
				const std::string &v = args[++argidx];
				if (v == "auto") { opt.final_mode = CompressorTree::FinalMode::AUTO; }
				else if (v == "ripple") { opt.final_mode = CompressorTree::FinalMode::RIPPLE; }
				else if (v == "prefix") { opt.final_mode = CompressorTree::FinalMode::PREFIX; }
				else if (v == "prefix-cmos") { opt.final_mode = CompressorTree::FinalMode::PREFIX_CMOS; } // SILIMATE
				else { log_cmd_error("arith_tree: unknown -final '%s'\n", v); }
				continue;
			}
			if (arg == "-no-fma") {
				opt.fma_fusion = false;
				continue;
			}
			if (arg == "-fma-chains") {
				opt.fma_chains = true;
				continue;
			}
			if (arg == "-schedule") {
				opt.schedule_arrival = true;
				continue;
			}
			if (arg == "-bit-offsets") {
				opt.bit_offsets = true;
				continue;
			}
			if (arg == "-sext-links") {
				opt.sext_links = true;
				continue;
			}
			if (arg == "-signed-links") {
				opt.signed_links = true;
				continue;
			}
			if (arg == "-cell-fa") {
				opt.cell_fa = true;
				continue;
			}
			if (arg == "-neg-links") {
				opt.neg_links = true;
				continue;
			}
			if (arg == "-sext-const") {
				opt.sext_const = true;
				continue;
			}
			if (arg == "-fuse-shifted-sums") {
				fuse_shifted_sums = true;
				continue;
			}
			if (arg == "-const-digits") {
				opt.const_digits = true;
				continue;
			}
			if (arg == "-min-width" && argidx + 1 < args.size()) {
				opt.min_width = atoi(args[++argidx].c_str());
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		if (fuse_shifted_sums)
			ShiftedSums().run(design, opt.min_width);

		int prefix_cmos = 0, prefix_kept = 0;
		for (auto mod : design->selected_modules()) {
			pool<IdString> negs = opt.neg_links ? neg_to_sub(mod) : pool<IdString>();
			// Rejoining moves the parent's other operand up a column, which only -bit-offsets can chain
			if (opt.bit_offsets)
				rejoin_stripped_lsbs(mod, opt.signed_links);
			ArithTreeWorker worker(opt, mod, negs);
			worker.run();
			sub_to_neg(mod, negs);
			prefix_cmos += worker.prefix_cmos;
			prefix_kept += worker.prefix_kept;
		}
		// SILIMATE
		if (opt.final_mode == CompressorTree::FinalMode::PREFIX_CMOS)
			log("Built %d final adder(s) from inverting gates; kept %d as AND/OR, reached late by a product.\n",
			    prefix_cmos, prefix_kept);
	}
} ArithTreePass;

PRIVATE_NAMESPACE_END
