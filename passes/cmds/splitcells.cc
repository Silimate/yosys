/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 */

#include "kernel/yosys.h"
#include "kernel/ff.h"
#include "kernel/sigtools.h"
#include "passes/silimate/ff_slice_name.h" // SILIMATE

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

// SILIMATE: what every slice of a cell copies from it: its type, connections, parameters and
// attributes, but with the ports, parameters and attributes that get cut left empty, to be set
// from the slice's own bits. Copying them at full width into each slice and then cutting them
// down (addCell(name, cell)) cost the cell's width per slice, so blasting a register took time
// quadratic in its width, and the long `rtl_bind` each slice copied and dropped fragmented the
// heap: 26 KB per bit of a memory register. Keys stay where they are in the cell, so slices come
// out as before.
struct SliceTemplate
{
	dict<IdString, SigSpec> connections;
	dict<IdString, Const> parameters;
	dict<IdString, Const> attributes;

	template<typename Keys, typename Value>
	static void clear(dict<IdString, Value> &values, const Keys &keys)
	{
		for (IdString key : keys) {
			auto it = values.find(key);
			if (it != values.end())
				it->second = Value();
		}
	}

	template<typename Ports, typename Params, typename Attrs>
	SliceTemplate(const Cell *cell, const Ports &cut_ports, const Params &cut_params, const Attrs &cut_attrs) :
			connections(cell->connections_), parameters(cell->parameters), attributes(cell->attributes)
	{
		clear(connections, cut_ports);
		clear(parameters, cut_params);
		clear(attributes, cut_attrs);
	}

	// Same as module->addCell(name, cell), but with the cut ports, parameters and attributes empty
	Cell *add(Module *module, IdString name, const Cell *cell) const
	{
		Cell *slice = module->addCell(name, cell->type);
		slice->connections_ = connections;
		slice->parameters = parameters;
		slice->attributes = attributes;
		return slice;
	}
};

struct SplitcellsWorker
{
	Module *module;
	SigMap sigmap;
	dict<SigBit, tuple<IdString,IdString,int>> bit_drivers_db;
	dict<SigBit, pool<tuple<IdString,IdString,int>>> bit_users_db;

	SplitcellsWorker(Module *module) : module(module), sigmap(module)
	{
		for (auto cell : module->cells()) {
			for (auto conn : cell->connections()) {
				if (!cell->output(conn.first)) continue;
				for (int i = 0; i < GetSize(conn.second); i++) {
					SigBit bit(sigmap(conn.second[i]));
					bit_drivers_db[bit] = tuple<IdString,IdString,int>(cell->name, conn.first, i);
				}
			}
		}

		for (auto cell : module->cells()) {
			for (auto conn : cell->connections()) {
				if (!cell->input(conn.first)) continue;
				for (int i = 0; i < GetSize(conn.second); i++) {
					SigBit bit(sigmap(conn.second[i]));
					if (!bit_drivers_db.count(bit)) continue;
					bit_users_db[bit].insert(tuple<IdString,IdString,int>(cell->name,
							conn.first, i-std::get<2>(bit_drivers_db[bit])));
				}
			}
		}

		for (auto wire : module->wires()) {
			if (!wire->name.isPublic()) continue;
			SigSpec sig(sigmap(wire));
			for (int i = 0; i < GetSize(sig); i++) {
				SigBit bit(sig[i]);
				if (!bit_drivers_db.count(bit)) continue;
				bit_users_db[bit].insert(tuple<IdString,IdString,int>(wire->name,
						IdString::Null, i-std::get<2>(bit_drivers_db[bit])));
			}
		}
	}

	int split(Cell *cell, const std::string &format, int limit, bool blast = false, const RtlBindShapes *shapes = nullptr)
	{
		if (cell->type.in(ID($and), ID($mux), ID($not), ID($or), ID($pmux), ID($xnor), ID($xor)))
		{
			SigSpec outsig = sigmap(cell->getPort(ID::Y));
			if (GetSize(outsig) <= 1) return 0;

			std::vector<int> slices;
			slices.push_back(0);

			int width = GetSize(outsig);
			width = std::min(width, GetSize(cell->getPort(ID::A)));
			if (cell->hasPort(ID::B))
				width = std::min(width, GetSize(cell->getPort(ID::B)));

			for (int i = 1; i < width; i++) {
				auto &last_users = bit_users_db[outsig[slices.back()]];
				auto &this_users = bit_users_db[outsig[i]];
				if ((last_users != this_users) || blast) slices.push_back(i);
			}
			if (GetSize(slices) <= 1) return 0;
			if (limit != -1 && GetSize(slices) > limit) { // skip if number of slices is above limit
				log_debug("Skipping %s cell %s/%s with high slice count %d.\n", cell->type.unescape(), module, cell, GetSize(slices));
				return 0;
			}
			slices.push_back(GetSize(outsig));

			log_debug("Splitting %s cell %s/%s into %d slices:\n", cell->type.unescape(), module, cell, GetSize(slices)-1);
			SliceTemplate slice_template(cell, std::vector<IdString>{ID::A, ID::B, ID::Y}, std::vector<IdString>{}, std::vector<IdString>{}); // SILIMATE
			for (int i = 1; i < GetSize(slices); i++)
			{
				int slice_msb = slices[i]-1;
				int slice_lsb = slices[i-1];

				std::string s = cell->name.str() + (slice_msb == slice_lsb ?
						stringf("%c%d%c", format[0], slice_lsb, format[1]) :
						stringf("%c%d%c%d%c", format[0], slice_msb, format[2], slice_lsb, format[1]));
				IdString slice_name = module->uniquify(std::move(s));

				Cell *slice = slice_template.add(module, slice_name, cell); // SILIMATE

				auto slice_signal = [&](const SigSpec &old_sig) -> SigSpec {
					SigSpec new_sig;
					for (int offset = slice_lsb; offset < GetSize(old_sig); offset += GetSize(outsig)) {
						int length = std::min(GetSize(old_sig)-offset, slice_msb-slice_lsb+1);
						new_sig.append(old_sig.extract(offset, length));
					}
					return new_sig;
				};

				// SILIMATE: cut from the cell's ports, not from full-width copies in the slice
				slice->setPort(ID::A, slice_signal(cell->getPort(ID::A)));
				if (slice->hasParam(ID::A_WIDTH))
					slice->setParam(ID::A_WIDTH, GetSize(slice->getPort(ID::A)));

				if (slice->hasPort(ID::B)) {
					slice->setPort(ID::B, slice_signal(cell->getPort(ID::B)));
					if (slice->hasParam(ID::B_WIDTH))
						slice->setParam(ID::B_WIDTH, GetSize(slice->getPort(ID::B)));
				}

				slice->setPort(ID::Y, slice_signal(cell->getPort(ID::Y)));
				if (slice->hasParam(ID::Y_WIDTH))
					slice->setParam(ID::Y_WIDTH, GetSize(slice->getPort(ID::Y)));
				if (slice->hasParam(ID::WIDTH))
					slice->setParam(ID::WIDTH, GetSize(slice->getPort(ID::Y)));

				log_debug("  slice %d: %s => %s\n", i, module->twines().str(slice_name), log_signal(slice->getPort(ID::Y)));
			}

			module->remove(cell);
			return GetSize(slices)-1;
		}

		if (cell->type.in(ID($ff), ID($dff), ID($dffe), ID($dffsr), ID($dffsre), ID($adff), ID($adffe), ID($aldff), ID($aldffe),
				ID($sdff), ID($sdffce), ID($sdffe), ID($dlatch), ID($dlatchsr), ID($adlatch)))
		{
			auto splitports = {ID::D, ID::Q, ID::AD, ID::SET, ID::CLR};
			auto splitparams = {ID::ARST_VALUE, ID::SRST_VALUE};

			SigSpec outsig = sigmap(cell->getPort(ID::Q));
			if (GetSize(outsig) <= 1) return 0;
			int width = GetSize(outsig);

			std::vector<int> slices;
			slices.push_back(0);

			for (int i = 1; i < width; i++) {
				auto &last_users = bit_users_db[outsig[slices.back()]];
				auto &this_users = bit_users_db[outsig[i]];
				if ((last_users != this_users) || blast) slices.push_back(i);
			}

			if (GetSize(slices) <= 1) return 0;
			if (limit != -1 && GetSize(slices) > limit) { // skip if number of slices is above limit
				log_debug("Skipping %s cell %s/%s with high slice count %d.\n", cell->type.unescape(), module, cell, GetSize(slices));
				return 0;
			}
			slices.push_back(GetSize(outsig));

			log_debug("Splitting %s cell %s/%s into %d slices:\n", cell->type.unescape(), module, cell, GetSize(slices)-1);
			SliceTemplate slice_template(cell, splitports, splitparams, std::vector<IdString>{ID(rtl_bind), ID(rtl_bind_status)}); // SILIMATE
			std::vector<RtlBindBit> binds; // SILIMATE
			if (shapes)
				binds = rtl_bind_expand(cell->get_string_attribute(ID(rtl_bind)));
			Cell *cell_named = nullptr; // SILIMATE: the slice named as the cell, renamed once the cell is gone
			for (int i = 1; i < GetSize(slices); i++)
			{
				int slice_msb = slices[i]-1;
				int slice_lsb = slices[i-1];
				// SILIMATE: named for the RTL bit it holds, else from the Q wire's bit numbering, see ff_slice_name
				std::string name;
				if (slice_lsb == slice_msb && GetSize(binds) == GetSize(cell->getPort(ID::Q)))
					name = ff_bind_slice_name(cell->name.str(), binds[slice_lsb], *shapes, format);
				if (name.empty())
					name = ff_slice_name(cell->name.str(), cell->getPort(ID::Q), slice_lsb, slice_msb, format, blast);
				IdString slice_name = module->uniquify(name);

				Cell *slice = slice_template.add(module, slice_name, cell); // SILIMATE
				if (name == cell->name.str())
					cell_named = slice;

				// SILIMATE: cut from the cell's ports and parameters, not from full-width copies in the slice
				for (IdString portname : splitports)
					if (cell->hasPort(portname))
						slice->setPort(portname, cell->getPort(portname).extract(slice_lsb, slice_msb-slice_lsb+1));

				for (IdString paramname : splitparams)
					if (cell->hasParam(paramname))
						slice->setParam(paramname, cell->getParam(paramname).extract(slice_lsb, slice_msb-slice_lsb+1));

				slice->setParam(ID::WIDTH, GetSize(slice->getPort(ID::Q)));

				// Add RTL bind attribute to the slice from a wide cell, read from the cell's rather than a copy
				slice_rtl_bind_attr(cell->attributes, slice->attributes, GetSize(cell->getPort(ID::Q)), slice_lsb, slice_msb); // SILIMATE

				log_debug("  slice %d: %s => %s\n", i, module->twines().unescaped_str(slice_name), log_signal(slice->getPort(ID::Q)));
			}

			IdString cell_name = cell->name; // SILIMATE
			module->remove(cell);
			if (cell_named)
				module->rename(cell_named, cell_name);
			return GetSize(slices)-1;
		}

		return 0;
	}
};

struct SplitcellsPass : public Pass {
	SplitcellsPass() : Pass("splitcells", "split up multi-bit cells") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    splitcells [options] [selection]\n");
		log("\n");
		log("This command splits multi-bit cells into smaller chunks, based on usage of the\n");
		log("cell output bits.\n");
		log("\n");
		log("This command operates only in cells such as $or, $and, and $mux, that are easily\n");
		log("cut into bit-slices.\n");
		log("\n");
		log("    -format char1[char2[char3]]\n");
		log("        the first char is inserted between the cell name and the bit index, the\n");
		log("        second char is appended to the cell name. e.g. -format () creates cell\n");
		log("        names like 'mycell(42)'. the 3rd character is the range separation\n");
		log("        character when creating multi-bit cells. the default is '[]:'.\n");
		log("\n");
		log("    -limit n\n");
		log("        max number of slices to split.\n");
		log("\n");
		log("    -blast\n");
		log("        blast all bits (do not look at usage of the cell output bits).\n");
		log("\n");
		// SILIMATE
		log("    -rtl-names\n");
		log("        name each 1-bit slice of a flop or latch for the RTL bit it holds, from\n");
		log("        its `rtl_bind` and the module's `rtl_bind_dims` and `rtl_bind_members`,\n");
		log("        rather than for the cell.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		std::string format;
		int limit = -1;
		bool blast = false, rtl_names = false; // SILIMATE

		log_header(design, "Executing SPLITCELLS pass (splitting up multi-bit cells).\n");

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++)
		{
			if (args[argidx] == "-format" && argidx+1 < args.size()) {
				format = args[++argidx];
				continue;
			}
			if (args[argidx] == "-limit" && argidx+1 < args.size()) {
				limit = std::stoi(args[++argidx]);
				continue;
			}
			if (args[argidx] == "-blast" && argidx+1 < args.size()) {
				blast = true;
				continue;
			}
			if (args[argidx] == "-rtl-names") { // SILIMATE
				rtl_names = true;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		if (GetSize(format) < 1) format += "[";
		if (GetSize(format) < 2) format += "]";
		if (GetSize(format) < 3) format += ":";

		for (auto module : design->selected_modules())
		{
			int count_split_pre = 0;
			int count_split_post = 0;
			RtlBindShapes shapes = rtl_names ? RtlBindShapes(module) : RtlBindShapes(); // SILIMATE

			while (1) {
				SplitcellsWorker worker(module);
				bool did_something = false;
				for (auto cell : module->selected_cells()) {
					int n = worker.split(cell, format, limit, blast, rtl_names ? &shapes : nullptr); // SILIMATE
					did_something |= (n != 0);
					count_split_pre += (n != 0);
					count_split_post += n;
				}
				if (!did_something)
					break;
			}

			if (count_split_pre)
				log("Split %d cells in module %s into %d cell slices.\n",
					count_split_pre, module, count_split_post);
		}
	}
} SplitnetsPass;

PRIVATE_NAMESPACE_END
