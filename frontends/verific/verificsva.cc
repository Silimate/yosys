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


// Currently supported SVA sequence and property syntax:
// https://yosyshq.readthedocs.io/projects/sby/en/latest/verific.html
//
// Next gen property syntax:
//   basic_property
//   [antecedent_condition] property
//   [antecedent_condition] always.. property
//   [antecedent_condition] eventually.. basic_property
//   [antecedent_condition] property until.. expression
//   [antecedent_condition] basic_property until.. basic_property      (assert/assume only)
//
// antecedent_condition:
//   sequence |->
//   sequence |=>
//
// basic_property:
//   sequence
//   not basic_property
//   nexttime basic_property
//   nexttime[N] basic_property
//   sequence #-# basic_property
//   sequence #=# basic_property
//   basic_property or basic_property           (cover only)
//   basic_property and basic_property          (assert/assume only)
//   basic_property implies basic_property
//   basic_property iff basic_property
//
// SILIMATE: what the grammar above leaves out is read by violates(), which nests any of: not, and, or, implies, iff, if/else, |->, |=>,
// #-#, #=#, nexttime, always, until, until_with, accept_on, reject_on, strong and weak. What only an endless trace could violate,
// such as a s_until b, is an error.
//
// sequence:
//   expression
//   sequence ##N sequence
//   sequence ##[*] sequence
//   sequence ##[+] sequence
//   sequence ##[N:M] sequence
//   sequence ##[N:$] sequence
//   expression [*]
//   expression [+]
//   expression [*N]
//   expression [*N:M]
//   expression [*N:$]
//   sequence or sequence
//   sequence and sequence
//   expression throughout sequence
//   sequence intersect sequence
//   sequence within sequence
//   first_match( sequence )
//   expression [=N]
//   expression [=N:M]
//   expression [=N:$]
//   expression [->N]
//   expression [->N:M]
//   expression [->N:$]


#include "kernel/yosys.h"
#include "frontends/verific/verific.h"

USING_YOSYS_NAMESPACE

#ifdef VERIFIC_NAMESPACE
using namespace Verific;
#endif

// SILIMATE: the importer's errors throw under verific_import()'s throw_errors (verific.h)
#define log_error verific_import_error

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
PRIVATE_NAMESPACE_BEGIN

// Non-deterministic FSM
struct SvaNFsmNode
{
	// Edge: Activate the target node if ctrl signal is true, consumes clock cycle
	// Link: Activate the target node if ctrl signal is true, doesn't consume clock cycle
	vector<pair<int, SigBit>> edges, links;
	bool is_cond_node;
};

// Non-deterministic FSM after resolving links
struct SvaUFsmNode
{
	// Edge: Activate the target node if all bits in ctrl signal are true, consumes clock cycle
	// Accept: This node functions as an accept node if all bits in ctrl signal are true
	vector<pair<int, SigSpec>> edges;
	vector<SigSpec> accept, cond;
	bool reachable;
};

// Deterministic FSM
struct SvaDFsmNode
{
	// A DFSM state corresponds to a set of NFSM states. We represent DFSM states as sorted vectors
	// of NFSM state node ids. Edge/accept controls are constants matched against the ctrl sigspec.
	SigSpec ctrl;
	vector<pair<vector<int>, Const>> edges;
	vector<Const> accept, reject;

	// additional temp data for getReject()
	Wire *ffoutwire;
	SigBit statesig;
	SigSpec nextstate;

	// additional temp data for getDFsm()
	int outnode;
};

struct SvaFsm
{
	Module *module;
	VerificClocking clocking;
	std::function<void (std::string)> parser_error;

	SigBit trigger_sig = State::S1, disable_sig;
	SigBit throughout_sig = State::S1;
	bool in_cond_mode = false;

	vector<SigBit> disable_stack;
	vector<SigBit> throughout_stack;

	int startNode, acceptNode, condNode;
	vector<SvaNFsmNode> nodes;

	vector<SvaUFsmNode> unodes;
	dict<vector<int>, SvaDFsmNode> dnodes;
	dict<pair<SigSpec, SigSpec>, SigBit> cond_eq_cache;
	bool materialized = false;

	SigBit final_accept_sig = State::Sx;
	SigBit final_reject_sig = State::Sx;

	SvaFsm(const VerificClocking &clking, SigBit trig = State::S1)
	{
		module = clking.module;
		clocking = clking;
		trigger_sig = trig;
		parser_error = [](std::string msg){ log_error("%s", msg); };

		startNode = createNode();
		acceptNode = createNode();

		in_cond_mode = true;
		condNode = createNode();
		in_cond_mode = false;
	}

	void pushDisable(SigBit sig)
	{
		log_assert(!materialized);

		disable_stack.push_back(disable_sig);

		if (disable_sig == State::S0)
			disable_sig = sig;
		else
			disable_sig = module->Or(NEW_ID, disable_sig, sig);
	}

	void popDisable()
	{
		log_assert(!materialized);
		log_assert(!disable_stack.empty());

		disable_sig = disable_stack.back();
		disable_stack.pop_back();
	}

	void pushThroughout(SigBit sig)
	{
		log_assert(!materialized);

		throughout_stack.push_back(throughout_sig);

		if (throughout_sig == State::S1)
			throughout_sig = sig;
		else
			throughout_sig = module->And(NEW_ID, throughout_sig, sig);
	}

	void popThroughout()
	{
		log_assert(!materialized);
		log_assert(!throughout_stack.empty());

		throughout_sig = throughout_stack.back();
		throughout_stack.pop_back();
	}

	int createNode(int link_node = -1)
	{
		log_assert(!materialized);

		int idx = GetSize(nodes);
		nodes.push_back(SvaNFsmNode());
		nodes.back().is_cond_node = in_cond_mode;
		if (link_node >= 0)
			createLink(link_node, idx);
		return idx;
	}

	int createStartNode()
	{
		return createNode(startNode);
	}

	void createEdge(int from_node, int to_node, SigBit ctrl = State::S1)
	{
		log_assert(!materialized);
		log_assert(0 <= from_node && from_node < GetSize(nodes));
		log_assert(0 <= to_node && to_node < GetSize(nodes));
		log_assert(from_node != acceptNode);
		log_assert(to_node != acceptNode);
		log_assert(from_node != condNode);
		log_assert(to_node != condNode);
		log_assert(to_node != startNode);

		if (from_node != startNode)
			log_assert(nodes.at(from_node).is_cond_node == nodes.at(to_node).is_cond_node);

		if (throughout_sig != State::S1) {
			if (ctrl != State::S1)
				ctrl = module->And(NEW_ID, throughout_sig, ctrl);
			else
				ctrl = throughout_sig;
		}

		nodes[from_node].edges.push_back(make_pair(to_node, ctrl));
	}

	void createLink(int from_node, int to_node, SigBit ctrl = State::S1)
	{
		log_assert(!materialized);
		log_assert(0 <= from_node && from_node < GetSize(nodes));
		log_assert(0 <= to_node && to_node < GetSize(nodes));
		log_assert(from_node != acceptNode);
		log_assert(from_node != condNode);
		log_assert(to_node != startNode);

		if (from_node != startNode)
			log_assert(nodes.at(from_node).is_cond_node == nodes.at(to_node).is_cond_node);

		if (throughout_sig != State::S1) {
			if (ctrl != State::S1)
				ctrl = module->And(NEW_ID, throughout_sig, ctrl);
			else
				ctrl = throughout_sig;
		}

		nodes[from_node].links.push_back(make_pair(to_node, ctrl));
	}

	void make_link_order(vector<int> &order, int node, int min)
	{
		order[node] = std::max(order[node], min);
		for (auto &it : nodes[node].links)
			make_link_order(order, it.first, order[node]+1);
	}

	// ----------------------------------------------------
	// Generating NFSM circuit to acquire accept signal

	SigBit getAccept()
	{
		log_assert(!materialized);
		materialized = true;

		vector<Wire*> state_wire(GetSize(nodes));
		vector<SigBit> state_sig(GetSize(nodes));
		vector<SigBit> next_state_sig(GetSize(nodes));

		// Create state signals

		{
			SigBit not_disable = State::S1;

			if (disable_sig != State::S0)
				not_disable = module->Not(NEW_ID, disable_sig);

			for (int i = 0; i < GetSize(nodes); i++)
			{
				Wire *w = module->addWire(NEW_ID);
				state_wire[i] = w;
				state_sig[i] = w;

				if (i == startNode)
					state_sig[i] = module->Or(NEW_ID, state_sig[i], trigger_sig);

				if (disable_sig != State::S0)
					state_sig[i] = module->And(NEW_ID, state_sig[i], not_disable);
			}
		}

		// Follow Links

		{
			vector<int> node_order(GetSize(nodes));
			vector<vector<int>> order_to_nodes;

			for (int i = 0; i < GetSize(nodes); i++)
				make_link_order(node_order, i, 0);

			for (int i = 0; i < GetSize(nodes); i++) {
				if (node_order[i] >= GetSize(order_to_nodes))
					order_to_nodes.resize(node_order[i]+1);
				order_to_nodes[node_order[i]].push_back(i);
			}

			for (int order = 0; order < GetSize(order_to_nodes); order++)
			for (int node : order_to_nodes[order])
			{
				for (auto &it : nodes[node].links)
				{
					int target = it.first;
					SigBit ctrl = state_sig[node];

					if (it.second != State::S1)
						ctrl = module->And(NEW_ID, ctrl, it.second);

					state_sig[target] = module->Or(NEW_ID, state_sig[target], ctrl);
				}
			}
		}

		// Construct activations

		{
			vector<SigSpec> activate_sig(GetSize(nodes));
			vector<SigBit> activate_bit(GetSize(nodes));

			for (int i = 0; i < GetSize(nodes); i++) {
				for (auto &it : nodes[i].edges)
					activate_sig[it.first].append(module->And(NEW_ID, state_sig[i], it.second));
			}

			for (int i = 0; i < GetSize(nodes); i++) {
				if (GetSize(activate_sig[i]) == 0)
					next_state_sig[i] = State::S0;
				else if (GetSize(activate_sig[i]) == 1)
					next_state_sig[i] = activate_sig[i];
				else
					next_state_sig[i] = module->ReduceOr(NEW_ID, activate_sig[i]);
			}
		}

		// Create state FFs

		for (int i = 0; i < GetSize(nodes); i++)
		{
			if (next_state_sig[i] != State::S0) {
				clocking.addDff(NEW_ID, next_state_sig[i], state_wire[i], State::S0);
			} else {
				module->connect(state_wire[i], State::S0);
			}
		}

		final_accept_sig = state_sig[acceptNode];
		return final_accept_sig;
	}

	// ----------------------------------------------------
	// Generating quantifier-based NFSM circuit to acquire reject signal

	SigBit getAnyAllRejectWorker(bool /* allMode */)
	{
		// FIXME
		log_abort();
	}

	SigBit getAnyReject()
	{
		return getAnyAllRejectWorker(false);
	}

	SigBit getAllReject()
	{
		return getAnyAllRejectWorker(true);
	}

	// ----------------------------------------------------
	// Generating DFSM circuit to acquire reject signal

	void node_to_unode(int node, int unode, SigSpec ctrl)
	{
		if (node == acceptNode)
			unodes[unode].accept.push_back(ctrl);

		if (node == condNode)
			unodes[unode].cond.push_back(ctrl);

		for (auto &it : nodes[node].edges) {
			if (it.second != State::S1) {
				SigSpec s = {ctrl, it.second};
				s.sort_and_unify();
				unodes[unode].edges.push_back(make_pair(it.first, s));
			} else {
				unodes[unode].edges.push_back(make_pair(it.first, ctrl));
			}
		}

		for (auto &it : nodes[node].links) {
			if (it.second != State::S1) {
				SigSpec s = {ctrl, it.second};
				s.sort_and_unify();
				node_to_unode(it.first, unode, s);
			} else {
				node_to_unode(it.first, unode, ctrl);
			}
		}
	}

	void mark_reachable_unode(int unode)
	{
		if (unodes[unode].reachable)
			return;

		unodes[unode].reachable = true;
		for (auto &it : unodes[unode].edges)
			mark_reachable_unode(it.first);
	}

	void usortint(vector<int> &vec)
	{
		vector<int> newvec;
		std::sort(vec.begin(), vec.end());
		for (int i = 0; i < GetSize(vec); i++)
			if (i == GetSize(vec)-1 || vec[i] != vec[i+1])
				newvec.push_back(vec[i]);
		vec.swap(newvec);
	}

	bool cmp_ctrl(const pool<SigBit> &ctrl_bits, const SigSpec &ctrl)
	{
		for (int i = 0; i < GetSize(ctrl); i++)
			if (ctrl_bits.count(ctrl[i]) == 0)
				return false;
		return true;
	}

	unsigned long long dfsm_edges = 0;

	void create_dnode(const vector<int> &state, bool firstmatch, bool condaccept)
	{
		if (dnodes.count(state) != 0)
			return;

		SvaDFsmNode dnode;
		dnodes[state] = SvaDFsmNode();

		for (int unode : state) {
			log_assert(unodes[unode].reachable);
			for (auto &it : unodes[unode].edges)
				dnode.ctrl.append(it.second);
			for (auto &it : unodes[unode].accept)
				dnode.ctrl.append(it);
			for (auto &it : unodes[unode].cond)
				dnode.ctrl.append(it);
		}

		dnode.ctrl.sort_and_unify();

		if (GetSize(dnode.ctrl) > verific_sva_fsm_limit) {
			if (verific_verbose >= 2) {
				log("    detected state explosion in DFSM generation:\n");
				dump();
				log("      ctrl signal: %s\n", log_signal(dnode.ctrl));
			}
			parser_error(stringf("SVA DFSM state ctrl signal has %d (>%d) bits. Stopping to prevent exponential design size explosion.\n",
					GetSize(dnode.ctrl), verific_sva_fsm_limit));
		}

		// SILIMATE: many states under that limit explode too, so the machine gets what 16 states at it take
		dfsm_edges += 1ull << GetSize(dnode.ctrl);
		if (dfsm_edges >> 4 > 1ull << verific_sva_fsm_limit)
			parser_error(stringf("SVA DFSM has more than %llu transitions. Stopping to prevent exponential design size explosion.\n",
					16ull << verific_sva_fsm_limit));

		for (unsigned long long i = 0; i < (1ull << GetSize(dnode.ctrl)); i++)
		{
			Const ctrl_val(i, GetSize(dnode.ctrl));
			pool<SigBit> ctrl_bits;

			for (int j = 0; j < GetSize(dnode.ctrl); j++)
				if (ctrl_val[j] == State::S1)
					ctrl_bits.insert(dnode.ctrl[j]);

			vector<int> new_state;
			bool accept = false, cond = false;

			for (int unode : state) {
				for (auto &it : unodes[unode].accept)
					if (cmp_ctrl(ctrl_bits, it))
						accept = true;
				for (auto &it : unodes[unode].cond)
					if (cmp_ctrl(ctrl_bits, it))
						cond = true;
			}

			bool new_state_cond = false;
			bool new_state_noncond = false;

			if (accept && condaccept)
				accept = cond;

			if (!accept || !firstmatch) {
				for (int unode : state)
				for (auto &it : unodes[unode].edges)
					if (cmp_ctrl(ctrl_bits, it.second)) {
						if (nodes.at(it.first).is_cond_node)
							new_state_cond = true;
						else
							new_state_noncond = true;
						new_state.push_back(it.first);
					}
			}

			if (accept)
				dnode.accept.push_back(ctrl_val);

			if (condaccept && (!new_state_cond || !new_state_noncond))
				new_state.clear();

			if (new_state.empty()) {
				if (!accept)
					dnode.reject.push_back(ctrl_val);
			} else {
				usortint(new_state);
				dnode.edges.push_back(make_pair(new_state, ctrl_val));
				create_dnode(new_state, firstmatch, condaccept);
			}
		}

		dnodes[state] = dnode;
	}

	void optimize_cond(vector<Const> &values)
	{
		bool did_something = true;

		while (did_something)
		{
			did_something = false;

			for (int i = 0; i < GetSize(values); i++)
			for (int j = 0; j < GetSize(values); j++)
			{
				if (i == j)
					continue;

				log_assert(GetSize(values[i]) == GetSize(values[j]));

				int delta_pos = -1;
				bool i_within_j = true;
				bool j_within_i = true;

				for (int k = 0; k < GetSize(values[i]); k++) {
					if (values[i][k] == State::Sa && values[j][k] != State::Sa) {
						i_within_j = false;
						continue;
					}
					if (values[i][k] != State::Sa && values[j][k] == State::Sa) {
						j_within_i = false;
						continue;
					}
					if (values[i][k] == values[j][k])
						continue;
					if (delta_pos >= 0)
						goto next_pair;
					delta_pos = k;
				}

				if (delta_pos >= 0 && i_within_j && j_within_i) {
					did_something = true;
					values[i].set(delta_pos, State::Sa);
					values[j] = values.back();
					values.pop_back();
					goto next_pair;
				}

				if (delta_pos < 0 && i_within_j) {
					did_something = true;
					values[i] = values.back();
					values.pop_back();
					goto next_pair;
				}

				if (delta_pos < 0 && j_within_i) {
					did_something = true;
					values[j] = values.back();
					values.pop_back();
					goto next_pair;
				}
		next_pair:;
			}
		}
	}

	SigBit make_cond_eq(const SigSpec &ctrl, const Const &value, SigBit enable = State::S1)
	{
		SigSpec sig_a, sig_b;

		log_assert(GetSize(ctrl) == GetSize(value));

		for (int i = 0; i < GetSize(ctrl); i++)
			if (value[i] != State::Sa) {
				sig_a.append(ctrl[i]);
				sig_b.append(value[i]);
			}

		if (GetSize(sig_a) == 0)
			return enable;

		if (enable != State::S1) {
			sig_a.append(enable);
			sig_b.append(State::S1);
		}

		auto key = make_pair(sig_a, sig_b);

		if (cond_eq_cache.count(key) == 0)
		{
			if (sig_b == State::S1)
				cond_eq_cache[key] = sig_a;
			else if (sig_b == State::S0)
				cond_eq_cache[key] = module->Not(NEW_ID, sig_a);
			else
				cond_eq_cache[key] = module->Eq(NEW_ID, sig_a, sig_b);

			if (verific_verbose >= 2) {
				log("    Cond: %s := %s == %s\n", log_signal(cond_eq_cache[key]),
						log_signal(sig_a), log_signal(sig_b));
			}
		}

		return cond_eq_cache.at(key);
	}

	void getFirstAcceptReject(SigBit *accept_p, SigBit *reject_p)
	{
		log_assert(!materialized);
		materialized = true;

		// Create unlinked NFSM

		unodes.resize(GetSize(nodes));

		for (int node = 0; node < GetSize(nodes); node++)
			node_to_unode(node, node, SigSpec());

		mark_reachable_unode(startNode);

		// Create DFSM

		create_dnode(vector<int>{startNode}, true, false);
		dnodes.sort();

		// Create DFSM Circuit

		SigSpec accept_sig, reject_sig;

		for (auto &it : dnodes)
		{
			SvaDFsmNode &dnode = it.second;
			dnode.ffoutwire = module->addWire(NEW_ID);
			dnode.statesig = dnode.ffoutwire;

			if (it.first == vector<int>{startNode})
				dnode.statesig = module->Or(NEW_ID, dnode.statesig, trigger_sig);

			// SILIMATE: as in getAccept()
			if (disable_sig != State::S0)
				dnode.statesig = module->And(NEW_ID, dnode.statesig, module->Not(NEW_ID, disable_sig));
		}

		for (auto &it : dnodes)
		{
			SvaDFsmNode &dnode = it.second;
			dict<vector<int>, vector<Const>> edge_cond;

			for (auto &edge : dnode.edges)
				edge_cond[edge.first].push_back(edge.second);

			for (auto &it : edge_cond) {
				optimize_cond(it.second);
				for (auto &value : it.second)
					dnodes.at(it.first).nextstate.append(make_cond_eq(dnode.ctrl, value, dnode.statesig));
			}

			if (accept_p) {
				vector<Const> accept_cond = dnode.accept;
				optimize_cond(accept_cond);
				for (auto &value : accept_cond)
					accept_sig.append(make_cond_eq(dnode.ctrl, value, dnode.statesig));
			}

			if (reject_p) {
				vector<Const> reject_cond = dnode.reject;
				optimize_cond(reject_cond);
				for (auto &value : reject_cond)
					reject_sig.append(make_cond_eq(dnode.ctrl, value, dnode.statesig));
			}
		}

		for (auto &it : dnodes)
		{
			SvaDFsmNode &dnode = it.second;
			if (GetSize(dnode.nextstate) == 0) {
				module->connect(dnode.ffoutwire, State::S0);
			} else
			if (GetSize(dnode.nextstate) == 1) {
				clocking.addDff(NEW_ID, dnode.nextstate, dnode.ffoutwire, State::S0);
			} else {
				SigSpec nextstate = module->ReduceOr(NEW_ID, dnode.nextstate);
				clocking.addDff(NEW_ID, nextstate, dnode.ffoutwire, State::S0);
			}
		}

		if (accept_p)
		{
			if (GetSize(accept_sig) == 0)
				final_accept_sig = State::S0;
			else if (GetSize(accept_sig) == 1)
				final_accept_sig = accept_sig;
			else
				final_accept_sig = module->ReduceOr(NEW_ID, accept_sig);
			*accept_p = final_accept_sig;
		}

		if (reject_p)
		{
			if (GetSize(reject_sig) == 0)
				final_reject_sig = State::S0;
			else if (GetSize(reject_sig) == 1)
				final_reject_sig = reject_sig;
			else
				final_reject_sig = module->ReduceOr(NEW_ID, reject_sig);
			*reject_p = final_reject_sig;
		}
	}

	SigBit getFirstAccept()
	{
		SigBit accept;
		getFirstAcceptReject(&accept, nullptr);
		return accept;
	}

	SigBit getReject()
	{
		SigBit reject;
		getFirstAcceptReject(nullptr, &reject);
		return reject;
	}

	void getDFsm(SvaFsm &output_fsm, int output_start_node, int output_accept_node, int output_reject_node = -1, bool firstmatch = true, bool condaccept = false)
	{
		log_assert(!materialized);
		materialized = true;

		// Create unlinked NFSM

		unodes.resize(GetSize(nodes));

		for (int node = 0; node < GetSize(nodes); node++)
			node_to_unode(node, node, SigSpec());

		mark_reachable_unode(startNode);

		// Create DFSM

		create_dnode(vector<int>{startNode}, firstmatch, condaccept);
		dnodes.sort();

		// Create DFSM Graph

		for (auto &it : dnodes)
		{
			SvaDFsmNode &dnode = it.second;
			dnode.outnode = output_fsm.createNode();

			if (it.first == vector<int>{startNode})
				output_fsm.createLink(output_start_node, dnode.outnode);

			if (output_accept_node >= 0) {
				vector<Const> accept_cond = dnode.accept;
				optimize_cond(accept_cond);
				for (auto &value : accept_cond)
					output_fsm.createLink(it.second.outnode, output_accept_node, make_cond_eq(dnode.ctrl, value));
			}

			if (output_reject_node >= 0) {
				vector<Const> reject_cond = dnode.reject;
				optimize_cond(reject_cond);
				for (auto &value : reject_cond)
					output_fsm.createLink(it.second.outnode, output_reject_node, make_cond_eq(dnode.ctrl, value));
			}
		}

		for (auto &it : dnodes)
		{
			SvaDFsmNode &dnode = it.second;
			dict<vector<int>, vector<Const>> edge_cond;

			for (auto &edge : dnode.edges)
				edge_cond[edge.first].push_back(edge.second);

			for (auto &it : edge_cond) {
				optimize_cond(it.second);
				for (auto &value : it.second)
					output_fsm.createEdge(dnode.outnode, dnodes.at(it.first).outnode, make_cond_eq(dnode.ctrl, value));
			}
		}
	}

	// ----------------------------------------------------
	// State dump for verbose log messages

	void dump_nodes()
	{
		if (nodes.empty())
			return;

		log("      non-deterministic encoding:\n");
		for (int i = 0; i < GetSize(nodes); i++)
		{
			log("        node %d:%s\n", i,
					i == startNode ? " [start]" :
					i == acceptNode ? " [accept]" :
					i == condNode ? " [cond]" : "");

			for (auto &it : nodes[i].edges) {
				if (it.second != State::S1)
					log("          edge %s -> %d\n", log_signal(it.second), it.first);
				else
					log("          edge -> %d\n", it.first);
			}

			for (auto &it : nodes[i].links) {
				if (it.second != State::S1)
					log("          link %s -> %d\n", log_signal(it.second), it.first);
				else
					log("          link -> %d\n", it.first);
			}
		}
	}

	void dump_unodes()
	{
		if (unodes.empty())
			return;

		log("      unlinked non-deterministic encoding:\n");
		for (int i = 0; i < GetSize(unodes); i++)
		{
			if (!unodes[i].reachable)
				continue;

			log("        unode %d:%s\n", i, i == startNode ? " [start]" : "");

			for (auto &it : unodes[i].edges) {
				if (!it.second.empty())
					log("          edge %s -> %d\n", log_signal(it.second), it.first);
				else
					log("          edge -> %d\n", it.first);
			}

			for (auto &ctrl : unodes[i].accept) {
				if (!ctrl.empty())
					log("          accept %s\n", log_signal(ctrl));
				else
					log("          accept\n");
			}

			for (auto &ctrl : unodes[i].cond) {
				if (!ctrl.empty())
					log("          cond %s\n", log_signal(ctrl));
				else
					log("          cond\n");
			}
		}
	}

	void dump_dnodes()
	{
		if (dnodes.empty())
			return;

		log("      deterministic encoding:\n");
		for (auto &it : dnodes)
		{
			std::string message;
			for (int i = 0; i < GetSize(it.first); i++)
				message += stringf("%s%d", i ? "," : "", it.first[i]);
			log("        dnode {%s}:%s\n", message, GetSize(it.first) == 1 && it.first[0] == startNode ? " [start]" : "");

			log("          ctrl %s\n", log_signal(it.second.ctrl));

			for (auto &edge : it.second.edges) {
				std::string message;
				for (int i = 0; i < GetSize(edge.first); i++)
					message += stringf("%s%d", i ? "," : "", edge.first[i]);
				log("          edge %s -> {%s}\n", log_signal(edge.second), message);
			}

			for (auto &value : it.second.accept)
				log("          accept %s\n", log_signal(value));

			for (auto &value : it.second.reject)
				log("          reject %s\n", log_signal(value));
		}
	}

	void dump()
	{
		if (!nodes.empty())
			log("      number of NFSM states: %d\n", GetSize(nodes));

		if (!unodes.empty()) {
			int count = 0;
			for (auto &unode : unodes)
				if (unode.reachable)
					count++;
			log("      number of reachable UFSM states: %d\n", count);
		}

		if (!dnodes.empty())
			log("      number of DFSM states: %d\n", GetSize(dnodes));

		if (verific_verbose >= 2) {
			dump_nodes();
			dump_unodes();
			dump_dnodes();
		}

		if (trigger_sig != State::S1)
			log("      trigger signal: %s\n", log_signal(trigger_sig));

		if (final_accept_sig != State::Sx)
			log("      accept signal: %s\n", log_signal(final_accept_sig));

		if (final_reject_sig != State::Sx)
			log("      reject signal: %s\n", log_signal(final_reject_sig));
	}
};

PRIVATE_NAMESPACE_END

YOSYS_NAMESPACE_BEGIN

pool<int> verific_sva_prims = {
	// Copy&paste from Verific 3.16_484_32_170630 Netlist.h
	PRIM_SVA_IMMEDIATE_ASSERT, PRIM_SVA_ASSERT, PRIM_SVA_COVER, PRIM_SVA_ASSUME,
	PRIM_SVA_EXPECT, PRIM_SVA_POSEDGE, PRIM_SVA_NOT, PRIM_SVA_FIRST_MATCH,
	PRIM_SVA_ENDED, PRIM_SVA_MATCHED, PRIM_SVA_CONSECUTIVE_REPEAT,
	PRIM_SVA_NON_CONSECUTIVE_REPEAT, PRIM_SVA_GOTO_REPEAT,
	PRIM_SVA_MATCH_ITEM_TRIGGER, PRIM_SVA_AND, PRIM_SVA_OR, PRIM_SVA_SEQ_AND,
	PRIM_SVA_SEQ_OR, PRIM_SVA_EVENT_OR, PRIM_SVA_OVERLAPPED_IMPLICATION,
	PRIM_SVA_NON_OVERLAPPED_IMPLICATION, PRIM_SVA_OVERLAPPED_FOLLOWED_BY,
	PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY, PRIM_SVA_INTERSECT, PRIM_SVA_THROUGHOUT,
	PRIM_SVA_WITHIN, PRIM_SVA_AT, PRIM_SVA_DISABLE_IFF, PRIM_SVA_SAMPLED,
	PRIM_SVA_ROSE, PRIM_SVA_FELL, PRIM_SVA_STABLE, PRIM_SVA_PAST,
	PRIM_SVA_MATCH_ITEM_ASSIGN, PRIM_SVA_SEQ_CONCAT, PRIM_SVA_IF,
	PRIM_SVA_RESTRICT, PRIM_SVA_TRIGGERED, PRIM_SVA_STRONG, PRIM_SVA_WEAK,
	PRIM_SVA_NEXTTIME, PRIM_SVA_S_NEXTTIME, PRIM_SVA_ALWAYS, PRIM_SVA_S_ALWAYS,
	PRIM_SVA_S_EVENTUALLY, PRIM_SVA_EVENTUALLY, PRIM_SVA_UNTIL, PRIM_SVA_S_UNTIL,
	PRIM_SVA_UNTIL_WITH, PRIM_SVA_S_UNTIL_WITH, PRIM_SVA_IMPLIES, PRIM_SVA_IFF,
	PRIM_SVA_ACCEPT_ON, PRIM_SVA_REJECT_ON, PRIM_SVA_SYNC_ACCEPT_ON,
	PRIM_SVA_SYNC_REJECT_ON, PRIM_SVA_GLOBAL_CLOCKING_DEF,
	PRIM_SVA_GLOBAL_CLOCKING_REF, PRIM_SVA_IMMEDIATE_ASSUME,
	PRIM_SVA_IMMEDIATE_COVER, OPER_SVA_SAMPLED, OPER_SVA_STABLE
};

struct VerificSvaImporter
{
	VerificImporter *importer = nullptr;
	Module *module = nullptr;

	Netlist *netlist = nullptr;
	Instance *root = nullptr;

	VerificClocking clocking;

	bool mode_assert = false;
	bool mode_assume = false;
	bool mode_cover = false;
	bool mode_trigger = false;

	Instance *net_to_ast_driver(Net *n)
	{
		if (n == nullptr)
			return nullptr;

		if (n->IsMultipleDriven())
			return nullptr;

		Instance *inst = n->Driver();

		if (inst == nullptr)
			return nullptr;

		if (!verific_sva_prims.count(inst->Type()))
			return nullptr;

		if (inst->Type() == PRIM_SVA_ROSE || inst->Type() == PRIM_SVA_FELL ||
				inst->Type() == PRIM_SVA_STABLE || inst->Type() == OPER_SVA_STABLE ||
				inst->Type() == PRIM_SVA_PAST || inst->Type() == PRIM_SVA_TRIGGERED)
			return nullptr;

		return inst;
	}

	Instance *get_ast_input(Instance *inst) { return net_to_ast_driver(inst->GetInput()); }
	Instance *get_ast_input1(Instance *inst) { return net_to_ast_driver(inst->GetInput1()); }
	Instance *get_ast_input2(Instance *inst) { return net_to_ast_driver(inst->GetInput2()); }
	Instance *get_ast_input3(Instance *inst) { return net_to_ast_driver(inst->GetInput3()); }
	Instance *get_ast_control(Instance *inst) { return net_to_ast_driver(inst->GetControl()); }

	// ----------------------------------------------------------
	// SVA Importer

	struct ParserErrorException {
	};

	[[noreturn]] void parser_error(std::string errmsg)
	{
		if (!importer->mode_keep && !importer->mode_sva_continue)
			log_error("%s", errmsg);
		log_warning("%s", errmsg);
		throw ParserErrorException();
	}

	[[noreturn]] void parser_error(std::string errmsg, linefile_type loc)
	{
		parser_error(stringf("%s at %s:%d.\n", errmsg, LineFile::GetFileName(loc), LineFile::GetLineNo(loc)));
	}

	[[noreturn]] void parser_error(std::string errmsg, Instance *inst)
	{
		parser_error(stringf("%s at %s (%s)", errmsg, inst->View()->Owner()->Name(), inst->Name()), inst->Linefile());
	}

	[[noreturn]] void parser_error(Instance *inst)
	{
		std::string msg;
		if (inst->Type() == PRIM_SVA_MATCH_ITEM_TRIGGER || inst->Type() == PRIM_SVA_MATCH_ITEM_ASSIGN)
		{
			msg = "SVA sequences with local variable assignments are currently not supported.\n";
		}

		parser_error(stringf("%sVerific SVA primitive %s (%s) is currently unsupported in this context",
				msg, inst->View()->Owner()->Name(), inst->Name()), inst->Linefile());
	}

	dict<Net*, bool> check_expression_cache;

	bool check_expression(Net *net, bool raise_error = false)
	{
		while (!check_expression_cache.count(net))
		{
			Instance *inst = net_to_ast_driver(net);

			if (inst == nullptr) {
				check_expression_cache[net] = true;
				break;
			}

			if (inst->Type() == PRIM_SVA_AT)
			{
				VerificClocking new_clocking(importer, net);
				log_assert(new_clocking.cond_net == nullptr);
				if (!clocking.property_matches_sequence(new_clocking))
					parser_error("Mixed clocking is currently not supported", inst);
				check_expression_cache[net] = check_expression(new_clocking.body_net, raise_error);
				break;
			}

			if (inst->Type() == PRIM_SVA_FIRST_MATCH || inst->Type() == PRIM_SVA_NOT)
			{
				check_expression_cache[net] = check_expression(inst->GetInput(), raise_error);
				break;
			}

			if (inst->Type() == PRIM_SVA_SEQ_OR || inst->Type() == PRIM_SVA_SEQ_AND || inst->Type() == PRIM_SVA_INTERSECT ||
					inst->Type() == PRIM_SVA_WITHIN || inst->Type() == PRIM_SVA_THROUGHOUT ||
					inst->Type() == PRIM_SVA_OR || inst->Type() == PRIM_SVA_AND)
			{
				check_expression_cache[net] = check_expression(inst->GetInput1(), raise_error) && check_expression(inst->GetInput2(), raise_error);
				break;
			}

			if (inst->Type() == PRIM_SVA_SEQ_CONCAT)
			{
				const char *sva_low_s = inst->GetAttValue("sva:low");
				const char *sva_high_s = inst->GetAttValue("sva:high");

				int sva_low = atoi(sva_low_s);
				int sva_high = atoi(sva_high_s);
				bool sva_inf = !strcmp(sva_high_s, "$");

				if (sva_low == 0 && sva_high == 0 && !sva_inf)
					check_expression_cache[net] = check_expression(inst->GetInput1(), raise_error) && check_expression(inst->GetInput2(), raise_error);
				else
					check_expression_cache[net] = false;
				break;
			}

			check_expression_cache[net] = false;
		}

		if (raise_error && !check_expression_cache.at(net))
			parser_error(net_to_ast_driver(net));
		return check_expression_cache.at(net);
	}

	SigBit parse_expression(Net *net)
	{
		check_expression(net, true);

		Instance *inst = net_to_ast_driver(net);

		if (inst == nullptr) {
			return importer->net_map_at(net);
		}

		if (inst->Type() == PRIM_SVA_AT)
		{
			VerificClocking new_clocking(importer, net);
			log_assert(new_clocking.cond_net == nullptr);
			if (!clocking.property_matches_sequence(new_clocking))
				parser_error("Mixed clocking is currently not supported", inst);
			return parse_expression(new_clocking.body_net);
		}

		if (inst->Type() == PRIM_SVA_FIRST_MATCH)
			return parse_expression(inst->GetInput());

		if (inst->Type() == PRIM_SVA_NOT)
			return module->Not(NEW_ID, parse_expression(inst->GetInput()));

		if (inst->Type() == PRIM_SVA_SEQ_OR || inst->Type() == PRIM_SVA_OR)
			return module->Or(NEW_ID, parse_expression(inst->GetInput1()), parse_expression(inst->GetInput2()));

		if (inst->Type() == PRIM_SVA_SEQ_AND || inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_INTERSECT ||
				inst->Type() == PRIM_SVA_WITHIN || inst->Type() == PRIM_SVA_THROUGHOUT || inst->Type() == PRIM_SVA_SEQ_CONCAT)
			return module->And(NEW_ID, parse_expression(inst->GetInput1()), parse_expression(inst->GetInput2()));

		log_abort();
	}

	bool check_zero_consecutive_repeat(Net *net)
	{
		Instance *inst = net_to_ast_driver(net);

		if (inst == nullptr)
			return false;

		if (inst->Type() != PRIM_SVA_CONSECUTIVE_REPEAT)
			return false;

		const char *sva_low_s = inst->GetAttValue("sva:low");
		int sva_low = atoi(sva_low_s);

		return sva_low == 0;
	}

	int parse_consecutive_repeat(SvaFsm &fsm, int start_node, Net *net, bool add_pre_delay, bool add_post_delay)
	{
		Instance *inst = net_to_ast_driver(net);

		log_assert(inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT);

		const char *sva_low_s = inst->GetAttValue("sva:low");
		const char *sva_high_s = inst->GetAttValue("sva:high");

		int sva_low = atoi(sva_low_s);
		int sva_high = atoi(sva_high_s);
		bool sva_inf = !strcmp(sva_high_s, "$");

		Net *body_net = inst->GetInput();

		if (add_pre_delay || add_post_delay)
			log_assert(sva_low == 0);

		if (sva_low == 0) {
			if (!add_pre_delay && !add_post_delay)
				parser_error("Possibly zero-length consecutive repeat must follow or precede a delay of at least one cycle", inst);
			sva_low++;
		}

		int node = fsm.createNode(start_node);
		start_node = node;

		if (add_pre_delay) {
			node = fsm.createNode(start_node);
			fsm.createEdge(start_node, node);
		}

		int prev_node = node;
		node = parse_sequence(fsm, node, body_net);

		for (int i = 1; i < sva_low; i++)
		{
			int next_node = fsm.createNode();
			fsm.createEdge(node, next_node);

			prev_node = node;
			node = parse_sequence(fsm, next_node, body_net);
		}

		if (sva_inf)
		{
			log_assert(prev_node >= 0);
			fsm.createEdge(node, prev_node);
		}
		else
		{
			for (int i = sva_low; i < sva_high; i++)
			{
				int next_node = fsm.createNode();
				fsm.createEdge(node, next_node);

				prev_node = node;
				node = parse_sequence(fsm, next_node, body_net);

				fsm.createLink(prev_node, node);
			}
		}

		if (add_post_delay) {
			int next_node = fsm.createNode();
			fsm.createEdge(node, next_node);
			node = next_node;
		}

		if (add_pre_delay || add_post_delay)
			fsm.createLink(start_node, node);

		return node;
	}

	int parse_sequence(SvaFsm &fsm, int start_node, Net *net)
	{
		if (check_expression(net)) {
			int node = fsm.createNode();
			fsm.createLink(start_node, node, parse_expression(net));
			return node;
		}

		Instance *inst = net_to_ast_driver(net);

		if (inst->Type() == PRIM_SVA_AT)
		{
			VerificClocking new_clocking(importer, net);
			log_assert(new_clocking.cond_net == nullptr);
			if (!clocking.property_matches_sequence(new_clocking))
				parser_error("Mixed clocking is currently not supported", inst);
			return parse_sequence(fsm, start_node, new_clocking.body_net);
		}

		if (inst->Type() == PRIM_SVA_FIRST_MATCH)
		{
			SvaFsm match_fsm(clocking);
			match_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			match_fsm.createLink(parse_sequence(match_fsm, match_fsm.createStartNode(), inst->GetInput()), match_fsm.acceptNode);

			int node = fsm.createNode();
			match_fsm.getDFsm(fsm, start_node, node);

			if (verific_verbose) {
				log("    First Match FSM:\n");
				match_fsm.dump();
			}

			return node;
		}

		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME)
		{
			const char *sva_low_s = inst->GetAttValue("sva:low");
			const char *sva_high_s = inst->GetAttValue("sva:high");

			int sva_low = atoi(sva_low_s);
			int sva_high = atoi(sva_high_s);
			log_assert(sva_low == sva_high);

			int node = start_node;

			for (int i = 0; i < sva_low; i++) {
				int next_node = fsm.createNode();
				fsm.createEdge(node, next_node);
				node = next_node;
			}

			return parse_sequence(fsm, node, inst->GetInput());
		}

		if (inst->Type() == PRIM_SVA_SEQ_CONCAT)
		{
			const char *sva_low_s = inst->GetAttValue("sva:low");
			const char *sva_high_s = inst->GetAttValue("sva:high");

			int sva_low = atoi(sva_low_s);
			int sva_high = atoi(sva_high_s);
			bool sva_inf = !strcmp(sva_high_s, "$");

			int node = -1;
			bool past_add_delay = false;

			if (check_zero_consecutive_repeat(inst->GetInput1()) && sva_low > 0) {
				node = parse_consecutive_repeat(fsm, start_node, inst->GetInput1(), false, true);
				sva_low--, sva_high--;
			} else {
				node = parse_sequence(fsm, start_node, inst->GetInput1());
			}

			if (check_zero_consecutive_repeat(inst->GetInput2()) && sva_low > 0) {
				past_add_delay = true;
				sva_low--, sva_high--;
			}

			for (int i = 0; i < sva_low; i++) {
				int next_node = fsm.createNode();
				fsm.createEdge(node, next_node);
				node = next_node;
			}

			if (sva_inf)
			{
				fsm.createEdge(node, node);
			}
			else
			{
				for (int i = sva_low; i < sva_high; i++)
				{
					int next_node = fsm.createNode();
					fsm.createEdge(node, next_node);
					fsm.createLink(node, next_node);
					node = next_node;
				}
			}

			if (past_add_delay)
				node = parse_consecutive_repeat(fsm, node, inst->GetInput2(), true, false);
			else
				node = parse_sequence(fsm, node, inst->GetInput2());

			return node;
		}

		if (inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT)
		{
			return parse_consecutive_repeat(fsm, start_node, net, false, false);
		}

		if (inst->Type() == PRIM_SVA_NON_CONSECUTIVE_REPEAT || inst->Type() == PRIM_SVA_GOTO_REPEAT)
		{
			const char *sva_low_s = inst->GetAttValue("sva:low");
			const char *sva_high_s = inst->GetAttValue("sva:high");

			int sva_low = atoi(sva_low_s);
			int sva_high = atoi(sva_high_s);
			bool sva_inf = !strcmp(sva_high_s, "$");

			Net *body_net = inst->GetInput();
			int node = fsm.createNode(start_node);

			SigBit cond = parse_expression(body_net);
			SigBit not_cond = module->Not(NEW_ID, cond);

			for (int i = 0; i < sva_low; i++)
			{
				int wait_node = fsm.createNode();
				fsm.createEdge(wait_node, wait_node, not_cond);

				if (i == 0)
					fsm.createLink(node, wait_node);
				else
					fsm.createEdge(node, wait_node);

				int next_node = fsm.createNode();
				fsm.createLink(wait_node, next_node, cond);

				node = next_node;
			}

			if (sva_inf)
			{
				int wait_node = fsm.createNode();
				fsm.createEdge(wait_node, wait_node, not_cond);
				fsm.createEdge(node, wait_node);
				fsm.createLink(wait_node, node, cond);
			}
			else
			{
				for (int i = sva_low; i < sva_high; i++)
				{
					int wait_node = fsm.createNode();
					fsm.createEdge(wait_node, wait_node, not_cond);

					if (i == 0)
						fsm.createLink(node, wait_node);
					else
						fsm.createEdge(node, wait_node);

					int next_node = fsm.createNode();
					fsm.createLink(wait_node, next_node, cond);

					fsm.createLink(node, next_node);
					node = next_node;
				}
			}

			if (inst->Type() == PRIM_SVA_NON_CONSECUTIVE_REPEAT)
				fsm.createEdge(node, node);

			return node;
		}

		if (inst->Type() == PRIM_SVA_SEQ_OR || inst->Type() == PRIM_SVA_OR)
		{
			int node = parse_sequence(fsm, start_node, inst->GetInput1());
			int node2 = parse_sequence(fsm, start_node, inst->GetInput2());
			fsm.createLink(node2, node);
			return node;
		}

		if (inst->Type() == PRIM_SVA_SEQ_AND || inst->Type() == PRIM_SVA_AND)
		{
			SvaFsm fsm1(clocking);
			fsm1.parser_error = [&](std::string msg) { this->parser_error(msg); };
			fsm1.createLink(parse_sequence(fsm1, fsm1.createStartNode(), inst->GetInput1()), fsm1.acceptNode);

			SvaFsm fsm2(clocking);
			fsm2.parser_error = [&](std::string msg) { this->parser_error(msg); };
			fsm2.createLink(parse_sequence(fsm2, fsm2.createStartNode(), inst->GetInput2()), fsm2.acceptNode);

			SvaFsm combined_fsm(clocking);
			combined_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			fsm1.getDFsm(combined_fsm, combined_fsm.createStartNode(), -1, combined_fsm.acceptNode);
			fsm2.getDFsm(combined_fsm, combined_fsm.createStartNode(), -1, combined_fsm.acceptNode);

			int node = fsm.createNode();
			combined_fsm.getDFsm(fsm, start_node, -1, node);

			if (verific_verbose)
			{
				log("    Left And FSM:\n");
				fsm1.dump();

				log("    Right And FSM:\n");
				fsm1.dump();

				log("    Combined And FSM:\n");
				combined_fsm.dump();
			}

			return node;
		}

		if (inst->Type() == PRIM_SVA_INTERSECT || inst->Type() == PRIM_SVA_WITHIN)
		{
			SvaFsm intersect_fsm(clocking);
			intersect_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };

			if (inst->Type() == PRIM_SVA_INTERSECT)
			{
				intersect_fsm.createLink(parse_sequence(intersect_fsm, intersect_fsm.createStartNode(), inst->GetInput1()), intersect_fsm.acceptNode);
			}
			else
			{
				int n = intersect_fsm.createNode();
				intersect_fsm.createLink(intersect_fsm.createStartNode(), n);
				intersect_fsm.createEdge(n, n);

				n = parse_sequence(intersect_fsm, n, inst->GetInput1());

				intersect_fsm.createLink(n, intersect_fsm.acceptNode);
				intersect_fsm.createEdge(n, n);
			}

			intersect_fsm.in_cond_mode = true;
			intersect_fsm.createLink(parse_sequence(intersect_fsm, intersect_fsm.createStartNode(), inst->GetInput2()), intersect_fsm.condNode);
			intersect_fsm.in_cond_mode = false;

			int node = fsm.createNode();
			intersect_fsm.getDFsm(fsm, start_node, node, -1, false, true);

			if (verific_verbose) {
				log("    Intersect FSM:\n");
				intersect_fsm.dump();
			}

			return node;
		}

		if (inst->Type() == PRIM_SVA_THROUGHOUT)
		{
			SigBit expr = parse_expression(inst->GetInput1());

			fsm.pushThroughout(expr);
			int node = parse_sequence(fsm, start_node, inst->GetInput2());
			fsm.popThroughout();

			return node;
		}

		parser_error(inst);
	}

	void get_fsm_accept_reject(SvaFsm &fsm, SigBit *accept_p, SigBit *reject_p, bool swap_accept_reject = false)
	{
		log_assert(accept_p != nullptr || reject_p != nullptr);

		if (swap_accept_reject)
			get_fsm_accept_reject(fsm, reject_p, accept_p);
		else if (reject_p == nullptr)
			*accept_p = fsm.getAccept();
		else if (accept_p == nullptr)
			*reject_p = fsm.getReject();
		else
			fsm.getFirstAcceptReject(accept_p, reject_p);
	}

	void check_eventually(Instance *inst)
	{
		if (mode_cover || mode_trigger)
			parser_error("Unsupported eventually cover", inst);

		const char *sva_low_s = inst->GetAttValue("sva:low");
		const char *sva_high_s = inst->GetAttValue("sva:high");
		int sva_low = atoi(sva_low_s);
		bool sva_inf = !strcmp(sva_high_s, "$");

		if (sva_low != 0 || !sva_inf)
			parser_error("Unsupported bounded eventually", inst);
	}

	// SILIMATE: whether INST, an eventually, is for violates(), which reads a cover's and one with a last cycle to happen in
	bool is_bounded_eventually(Instance *inst)
	{
		const char *sva_high_s = inst->GetAttValue("sva:high");
		return mode_cover || (!mode_trigger && sva_high_s != nullptr && strcmp(sva_high_s, "$"));
	}

	bool eventually_property(Net *&net, SigBit &trig)
	{
		Instance *inst = net_to_ast_driver(net);

		if (inst == nullptr)
			return false;

		if (clocking.cond_net != nullptr) {
			trig = importer->net_map_at(clocking.cond_net);
			if (!clocking.cond_pol)
				trig = module->Not(NEW_ID, trig);
		} else {
			trig = State::S1;
		}

		if (inst->Type() == PRIM_SVA_S_EVENTUALLY || inst->Type() == PRIM_SVA_EVENTUALLY)
		{
			if (is_bounded_eventually(inst))
				return false;

			check_eventually(inst);

			net = inst->GetInput();
			clocking.cond_net = nullptr;

			return true;
		}

		if (inst->Type() == PRIM_SVA_OVERLAPPED_IMPLICATION ||
				inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION)
		{
			Net *antecedent_net = inst->GetInput1();
			Net *consequent_net = inst->GetInput2();

			Instance *consequent_inst = net_to_ast_driver(consequent_net);

			if (consequent_inst == nullptr)
				return false;

			if (consequent_inst->Type() != PRIM_SVA_S_EVENTUALLY && consequent_inst->Type() != PRIM_SVA_EVENTUALLY)
				return false;

			if (is_bounded_eventually(consequent_inst))
				return false;

			check_eventually(consequent_inst);

			int node;

			SvaFsm antecedent_fsm(clocking, trig);
			antecedent_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			node = parse_sequence(antecedent_fsm, antecedent_fsm.createStartNode(), antecedent_net);
			if (inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION) {
				int next_node = antecedent_fsm.createNode();
				antecedent_fsm.createEdge(node, next_node);
				node = next_node;
			}
			antecedent_fsm.createLink(node, antecedent_fsm.acceptNode);

			trig = antecedent_fsm.getAccept();
			net = consequent_inst->GetInput();
			clocking.cond_net = nullptr;

			if (verific_verbose) {
				log("    Eventually Antecedent FSM:\n");
				antecedent_fsm.dump();
			}

			return true;
		}

		return false;
	}

	void parse_property(Net *net, SigBit *accept_p, SigBit *reject_p)
	{
		Instance *inst = net_to_ast_driver(net);

		SigBit trig = State::S1;

		if (clocking.cond_net != nullptr) {
			trig = importer->net_map_at(clocking.cond_net);
			if (!clocking.cond_pol)
				trig = module->Not(NEW_ID, trig);
		}

		if (inst == nullptr)
		{
			if (trig != State::S1) {
				if (accept_p != nullptr)
					*accept_p = module->And(NEW_ID, trig, importer->net_map_at(net));
				if (reject_p != nullptr)
					*reject_p = module->And(NEW_ID, trig, module->Not(NEW_ID, importer->net_map_at(net)));
			} else {
				if (accept_p != nullptr)
					*accept_p = importer->net_map_at(net);
				if (reject_p != nullptr)
					*reject_p = module->Not(NEW_ID, importer->net_map_at(net));
			}
		}
		else
		if (inst->Type() == PRIM_SVA_OVERLAPPED_IMPLICATION ||
				inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION ||
				(mode_cover && (
					inst->Type() == PRIM_SVA_OVERLAPPED_FOLLOWED_BY ||
					inst->Type() == PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY)))
		{
			Net *antecedent_net = inst->GetInput1();
			Net *consequent_net = inst->GetInput2();
			int node;

			SvaFsm antecedent_fsm(clocking, trig);
			antecedent_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			node = parse_sequence(antecedent_fsm, antecedent_fsm.createStartNode(), antecedent_net);
			if (inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION || inst->Type() == PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY) {
				int next_node = antecedent_fsm.createNode();
				antecedent_fsm.createEdge(node, next_node);
				node = next_node;
			}

			Instance *consequent_inst = net_to_ast_driver(consequent_net);

			if (consequent_inst && (consequent_inst->Type() == PRIM_SVA_UNTIL || consequent_inst->Type() == PRIM_SVA_S_UNTIL ||
					consequent_inst->Type() == PRIM_SVA_UNTIL_WITH || consequent_inst->Type() == PRIM_SVA_S_UNTIL_WITH ||
					consequent_inst->Type() == PRIM_SVA_ALWAYS || consequent_inst->Type() == PRIM_SVA_S_ALWAYS))
			{
				bool until_with = consequent_inst->Type() == PRIM_SVA_UNTIL_WITH || consequent_inst->Type() == PRIM_SVA_S_UNTIL_WITH;

				Net *until_net = nullptr;
				if (consequent_inst->Type() == PRIM_SVA_ALWAYS || consequent_inst->Type() == PRIM_SVA_S_ALWAYS)
				{
					consequent_net = consequent_inst->GetInput();
					consequent_inst = net_to_ast_driver(consequent_net);
				}
				else
				{
					until_net = consequent_inst->GetInput2();
					consequent_net = consequent_inst->GetInput1();
					consequent_inst = net_to_ast_driver(consequent_net);
				}

				SigBit until_sig = until_net ? parse_expression(until_net) : RTLIL::S0;
				SigBit not_until_sig = module->Not(NEW_ID, until_sig);
				antecedent_fsm.createEdge(node, node, not_until_sig);

				antecedent_fsm.createLink(node, antecedent_fsm.acceptNode, until_with ? State::S1 : not_until_sig);
			}
			else
			{
				antecedent_fsm.createLink(node, antecedent_fsm.acceptNode);
			}

			SigBit antecedent_match = antecedent_fsm.getAccept();

			if (verific_verbose) {
				log("    Antecedent FSM:\n");
				antecedent_fsm.dump();
			}

			bool consequent_not = false;
			if (consequent_inst && consequent_inst->Type() == PRIM_SVA_NOT) {
				consequent_not = true;
				consequent_net = consequent_inst->GetInput();
				consequent_inst = net_to_ast_driver(consequent_net);
			}

			SvaFsm consequent_fsm(clocking, antecedent_match);
			consequent_fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			node = parse_sequence(consequent_fsm, consequent_fsm.createStartNode(), consequent_net);
			consequent_fsm.createLink(node, consequent_fsm.acceptNode);

			get_fsm_accept_reject(consequent_fsm, accept_p, reject_p, consequent_not);

			if (verific_verbose) {
				log("    Consequent FSM:\n");
				consequent_fsm.dump();
			}
		}
		else
		{
			bool prop_not = inst->Type() == PRIM_SVA_NOT;
			if (prop_not) {
				net = inst->GetInput();
				inst = net_to_ast_driver(net);
			}

			SvaFsm fsm(clocking, trig);
			fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
			int node = parse_sequence(fsm, fsm.createStartNode(), net);
			fsm.createLink(node, fsm.acceptNode);

			get_fsm_accept_reject(fsm, accept_p, reject_p, prop_not);

			if (verific_verbose) {
				log("    Sequence FSM:\n");
				fsm.dump();
			}
		}
	}

	// ----------------------------------------------------------
	// SILIMATE: properties past the grammar parse_property() reads, by what violates them

	// 1 while accept_on ends the attempts of the property being read
	SigBit abort_sig = State::S0;

	// Whether it reads an accept_on or reject_on that isn't the sync_ one, whose condition counts at any time: it's read only at the
	// property's clock, so the cell is marked sva_async_abort for a tool whose inputs may change between its edges
	bool async_abort = false;

	bool is_sequence_type(Instance *inst)
	{
		return inst->Type() == PRIM_SVA_FIRST_MATCH || inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME ||
				inst->Type() == PRIM_SVA_SEQ_CONCAT || inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT ||
				inst->Type() == PRIM_SVA_NON_CONSECUTIVE_REPEAT || inst->Type() == PRIM_SVA_GOTO_REPEAT ||
				inst->Type() == PRIM_SVA_SEQ_OR || inst->Type() == PRIM_SVA_OR || inst->Type() == PRIM_SVA_SEQ_AND ||
				inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_INTERSECT || inst->Type() == PRIM_SVA_WITHIN ||
				inst->Type() == PRIM_SVA_THROUGHOUT;
	}

	// The body of a clocked property or sequence, whose clock must be this property's
	Net *unclocked(Net *net)
	{
		for (Instance *inst = net_to_ast_driver(net); inst != nullptr && inst->Type() == PRIM_SVA_AT; inst = net_to_ast_driver(net)) {
			VerificClocking new_clocking(importer, net);
			if (new_clocking.cond_net != nullptr || !clocking.property_matches_sequence(new_clocking))
				parser_error("Mixed clocking is currently not supported", inst);
			net = new_clocking.body_net;
		}
		return net;
	}

	// Whether parse_sequence() reads NET
	bool is_sequence(Net *net)
	{
		net = unclocked(net);
		if (check_expression(net))
			return true;

		Instance *inst = net_to_ast_driver(net);
		if (!is_sequence_type(inst))
			return false;
		if (inst->Type() == PRIM_SVA_FIRST_MATCH || inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME ||
				inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT || inst->Type() == PRIM_SVA_NON_CONSECUTIVE_REPEAT ||
				inst->Type() == PRIM_SVA_GOTO_REPEAT)
			return is_sequence(inst->GetInput());
		return is_sequence(inst->GetInput1()) && is_sequence(inst->GetInput2());
	}

	// Whether every match of the sequence NET ends within a set number of cycles
	bool is_bounded(Net *net)
	{
		net = unclocked(net);
		if (check_expression(net))
			return true;

		Instance *inst = net_to_ast_driver(net);
		const char *sva_high_s = inst->GetAttValue("sva:high");
		if (inst->Type() == PRIM_SVA_NON_CONSECUTIVE_REPEAT || inst->Type() == PRIM_SVA_GOTO_REPEAT ||
				(sva_high_s != nullptr && !strcmp(sva_high_s, "$")))
			return false;
		if (inst->Type() == PRIM_SVA_FIRST_MATCH || inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME ||
				inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT)
			return is_bounded(inst->GetInput());
		return is_bounded(inst->GetInput1()) && is_bounded(inst->GetInput2());
	}

	// The fewest and the most cycles a match of the sequence NET, which is_bounded(), takes
	std::pair<int, int> lengths(Net *net)
	{
		net = unclocked(net);
		if (check_expression(net))
			return {1, 1};

		Instance *inst = net_to_ast_driver(net);
		int low, high;
		bool inf;
		parse_range(inst, low, high, inf);
		if (inst->Type() == PRIM_SVA_FIRST_MATCH)
			return lengths(inst->GetInput());
		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME) {
			auto [least, most] = lengths(inst->GetInput());
			return {low + least, low + most};
		}
		if (inst->Type() == PRIM_SVA_CONSECUTIVE_REPEAT) {
			auto [least, most] = lengths(inst->GetInput());
			return {low * least, high * most};
		}
		auto [least_a, most_a] = lengths(inst->GetInput1());
		auto [least_b, most_b] = lengths(inst->GetInput2());
		if (inst->Type() == PRIM_SVA_SEQ_CONCAT)
			return {least_a + low + least_b - 1, most_a + high + most_b - 1};
		if (inst->Type() == PRIM_SVA_SEQ_OR || inst->Type() == PRIM_SVA_OR)
			return {std::min(least_a, least_b), std::max(most_a, most_b)};
		if (inst->Type() == PRIM_SVA_THROUGHOUT || inst->Type() == PRIM_SVA_WITHIN)
			return {least_b, most_b};
		if (inst->Type() == PRIM_SVA_INTERSECT)
			return {std::max(least_a, least_b), std::min(most_a, most_b)};
		return {std::max(least_a, least_b), std::max(most_a, most_b)};
	}

	// Whether NET is a sequence each attempt at which has one match at most, as all take as many cycles
	bool has_one_length(Net *net)
	{
		if (!is_sequence(net) || !is_bounded(net))
			return false;
		auto [least, most] = lengths(net);
		return least == most;
	}

	// Whether INST, an if, has no else, or one that's always 1, which Verific gives for none
	bool is_lone_if(Instance *inst) { return inst->Type() == PRIM_SVA_IF && (inst->GetInput1() == nullptr || inst->GetInput1()->IsPwr()); }

	// Whether an attempt at the property NET may be vacuous, as IEEE 1800 16.14.8 has it, by an antecedent with no match or that fails,
	// a false condition with no else, or an abort: one that holds, one that fails or any
	enum class Outcome { holds, fails, any };
	bool may_be_vacuous(Net *net, Outcome outcome = Outcome::any)
	{
		int strength;
		net = unwrapped(net, strength);
		if (is_sequence(net))
			return false;
		Instance *inst = net_to_ast_driver(net);
		// an implication fails, and a followed-by holds, only by a match, and an abort decides one way
		if (is_implication(inst) || is_followed_by(inst))
			return outcome != (is_implication(inst) ? Outcome::fails : Outcome::holds) || may_be_vacuous(inst->GetInput2(), outcome);
		if (is_abort(inst)) {
			bool accepts = inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_SYNC_ACCEPT_ON;
			return outcome != (accepts ? Outcome::fails : Outcome::holds) || may_be_vacuous(inst->GetInput2(), outcome);
		}
		// an implies fails only if its antecedent holds, and an if with no else only if its condition does
		if (inst->Type() == PRIM_SVA_IMPLIES)
			return outcome != Outcome::fails || may_be_vacuous(inst->GetInput1(), Outcome::holds) || may_be_vacuous(inst->GetInput2(), outcome);
		if (is_lone_if(inst))
			return outcome != Outcome::fails || may_be_vacuous(inst->GetInput2(), outcome);
		if (inst->Type() == PRIM_SVA_NOT)
			return may_be_vacuous(inst->GetInput(), outcome == Outcome::holds ? Outcome::fails : outcome == Outcome::fails ? Outcome::holds : outcome);
		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME)
			return may_be_vacuous(inst->GetInput(), outcome);
		if (inst->Type() == PRIM_SVA_ALWAYS || inst->Type() == PRIM_SVA_S_ALWAYS || inst->Type() == PRIM_SVA_EVENTUALLY ||
				inst->Type() == PRIM_SVA_S_EVENTUALLY)
			return may_be_vacuous(inst->GetInput());
		if (inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_OR) {
			// one side that can't be is enough, and where one side decides it, that it isn't as it does
			if (!may_be_vacuous(inst->GetInput1()) || !may_be_vacuous(inst->GetInput2()))
				return false;
			if (outcome != (inst->Type() == PRIM_SVA_AND ? Outcome::fails : Outcome::holds))
				return true;
		} else if (inst->Type() != PRIM_SVA_IF)
			outcome = Outcome::any;
		return may_be_vacuous(inst->GetInput1(), outcome) || may_be_vacuous(inst->GetInput2(), outcome);
	}

	// Whether parse_property() reads NET
	bool is_basic_property(Net *net)
	{
		Instance *inst = net_to_ast_driver(net);
		if (inst == nullptr)
			return true;

		if (inst->Type() == PRIM_SVA_OVERLAPPED_IMPLICATION || inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION ||
				(mode_cover && (inst->Type() == PRIM_SVA_OVERLAPPED_FOLLOWED_BY || inst->Type() == PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY)))
		{
			if (!is_sequence(inst->GetInput1()))
				return false;
			net = inst->GetInput2();
			inst = net_to_ast_driver(net);
			if (inst != nullptr && (inst->Type() == PRIM_SVA_ALWAYS || inst->Type() == PRIM_SVA_S_ALWAYS)) {
				// it takes a cover's to be hit by the first cycle it holds in, and reads one with a range as if it had none
				if (mode_cover)
					return false;
				int low, high;
				bool inf;
				parse_range(inst, low, high, inf);
				if (low != 0 || !inf)
					return false;
				net = inst->GetInput();
			} else
			if (inst != nullptr && (inst->Type() == PRIM_SVA_UNTIL || inst->Type() == PRIM_SVA_S_UNTIL ||
					inst->Type() == PRIM_SVA_UNTIL_WITH || inst->Type() == PRIM_SVA_S_UNTIL_WITH)) {
				if (mode_cover || !check_expression(inst->GetInput2()))
					return false;
				net = inst->GetInput1();
			}
			inst = net_to_ast_driver(net);
		}

		if (inst != nullptr && inst->Type() == PRIM_SVA_NOT)
			net = inst->GetInput();
		else if (is_and(inst))
			return false;
		return is_sequence(net);
	}

	// An "and", which is violated as either side is, and covered as both are. As a sequence's it takes one machine for both, whose states multiply.
	bool is_and(Instance *inst) { return inst != nullptr && (inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_SEQ_AND); }

	SigBit sva_not(SigBit a) { return a == State::S0 ? SigBit(State::S1) : a == State::S1 ? SigBit(State::S0) : SigBit(module->Not(NEW_ID, a)); }

	SigBit sva_and(SigBit a, SigBit b)
	{
		if (a == State::S0 || b == State::S0)
			return State::S0;
		return a == State::S1 ? b : b == State::S1 ? a : SigBit(module->And(NEW_ID, a, b));
	}

	SigBit sva_or(SigBit a, SigBit b) { return sva_not(sva_and(sva_not(a), sva_not(b))); }

	SigBit unaborted(SigBit sig) { return sva_and(sig, sva_not(abort_sig)); }

	// SIG in the cycle before, N times over
	SigBit delayed(SigBit sig, int n = 1)
	{
		for (; n > 0 && sig != State::S0; n--) {
			Wire *w = module->addWire(NEW_ID);
			clocking.addDff(NEW_ID, sig, w, State::S0);
			sig = unaborted(w);
		}
		return sig;
	}

	// Whether SIG has been 1, in this cycle or one before, and since then CTRL was in each before this one
	SigBit ongoing(SigBit sig, SigBit ctrl = State::S1)
	{
		if (sig == State::S0)
			return sig;
		Wire *w = module->addWire(NEW_ID);
		SigBit now = unaborted(sva_or(sig, w));
		clocking.addDff(NEW_ID, sva_and(now, ctrl), w, State::S0);
		return now;
	}

	// One of the attempts SIG starts, any one: a solver looking for a violation picks it. An assumption must rule out every attempt's.
	SigBit one_of(SigBit sig, Instance *inst)
	{
		if (mode_assume)
			parser_error(inst);
		Wire *done = module->addWire(NEW_ID);
		SigBit pick = sva_and(sva_and(sig, module->Anyseq(NEW_ID, 1)), sva_not(done));
		clocking.addDff(NEW_ID, sva_or(pick, done), done, State::S0);
		return pick;
	}

	void parse_range(Instance *inst, int &low, int &high, bool &inf)
	{
		const char *sva_low_s = inst->GetAttValue("sva:low");
		const char *sva_high_s = inst->GetAttValue("sva:high");
		low = sva_low_s != nullptr ? atoi(sva_low_s) : 0;
		inf = sva_high_s == nullptr || !strcmp(sva_high_s, "$");
		high = inf ? low : atoi(sva_high_s);
	}

	void parse_attempts(Net *net, SigBit start, SigBit *accept_p, SigBit *reject_p)
	{
		SvaFsm fsm(clocking, start);
		fsm.parser_error = [&](std::string msg) { this->parser_error(msg); };
		if (abort_sig != State::S0)
			fsm.pushDisable(abort_sig);
		int node = parse_sequence(fsm, fsm.createStartNode(), net);
		fsm.createLink(node, fsm.acceptNode);
		get_fsm_accept_reject(fsm, accept_p, reject_p);
	}

	bool is_implication(Instance *inst)
	{
		return inst->Type() == PRIM_SVA_OVERLAPPED_IMPLICATION || inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION;
	}
	bool is_followed_by(Instance *inst)
	{
		return inst->Type() == PRIM_SVA_OVERLAPPED_FOLLOWED_BY || inst->Type() == PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY;
	}
	bool is_abort(Instance *inst)
	{
		return inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_SYNC_ACCEPT_ON || inst->Type() == PRIM_SVA_REJECT_ON ||
				inst->Type() == PRIM_SVA_SYNC_REJECT_ON;
	}
	int step(Instance *inst)
	{
		return inst->Type() == PRIM_SVA_NON_OVERLAPPED_IMPLICATION || inst->Type() == PRIM_SVA_NON_OVERLAPPED_FOLLOWED_BY ? 1 : 0;
	}

	// The body of strong() or weak(), with STRENGTH set to 1 or -1 for them, 0 for neither
	Net *unwrapped(Net *net, int &strength)
	{
		strength = 0;
		net = unclocked(net);
		for (Instance *inst = net_to_ast_driver(net); inst != nullptr && (inst->Type() == PRIM_SVA_STRONG || inst->Type() == PRIM_SVA_WEAK);
				inst = net_to_ast_driver(net)) {
			strength = inst->Type() == PRIM_SVA_STRONG ? 1 : -1;
			net = unclocked(inst->GetInput());
		}
		return net;
	}

	SigBit abort_condition(Instance *inst)
	{
		async_abort |= inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_REJECT_ON;
		return parse_expression(inst->GetInput1());
	}

	// Whether the property NET is decided by the cycle it's attempted in alone, as an expression is: 1 in VALUE where it holds. With
	// no VALUE nothing is made.
	bool is_state(Net *net, SigBit *value = nullptr)
	{
		int strength;
		net = unwrapped(net, strength);

		if (check_expression(net)) {
			if (value != nullptr)
				*value = parse_expression(net);
			return true;
		}

		Instance *inst = net_to_ast_driver(net);
		SigBit a, b, *a_p = value ? &a : nullptr, *b_p = value ? &b : nullptr;

		if (inst->Type() == PRIM_SVA_NOT) {
			if (!is_state(inst->GetInput(), a_p))
				return false;
			if (value != nullptr)
				*value = sva_not(a);
			return true;
		}

		if (inst->Type() == PRIM_SVA_IF) {
			if (!is_state(inst->GetInput2()) || !is_state(inst->GetInput1()))
				return false;
			if (value != nullptr) {
				SigBit cond = parse_expression(inst->GetInput3());
				is_state(inst->GetInput2(), &a);
				is_state(inst->GetInput1(), &b);
				*value = sva_and(sva_or(sva_not(cond), a), sva_or(cond, b));
			}
			return true;
		}

		if (is_abort(inst)) {
			if (!is_state(inst->GetInput2(), a_p))
				return false;
			if (value != nullptr) {
				b = abort_condition(inst);
				*value = inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_SYNC_ACCEPT_ON ? sva_or(a, b) : sva_and(a, sva_not(b));
			}
			return true;
		}

		bool implies = inst->Type() == PRIM_SVA_IMPLIES || inst->Type() == PRIM_SVA_OVERLAPPED_IMPLICATION;
		bool both = inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_OVERLAPPED_FOLLOWED_BY;
		if (!implies && !both && inst->Type() != PRIM_SVA_OR && inst->Type() != PRIM_SVA_IFF)
			return false;
		if (!is_state(inst->GetInput1()) || !is_state(inst->GetInput2()))
			return false;
		if (value != nullptr) {
			is_state(inst->GetInput1(), a_p);
			is_state(inst->GetInput2(), b_p);
			if (inst->Type() == PRIM_SVA_IFF)
				*value = sva_or(sva_and(a, b), sva_and(sva_not(a), sva_not(b)));
			else
				*value = both ? sva_and(a, b) : sva_or(implies ? sva_not(a) : a, b);
		}
		return true;
	}

	SigBit state(Net *net)
	{
		SigBit value;
		is_state(net, &value);
		return value;
	}

	// Whether the one attempt at NET that TOKEN starts has been decided by this cycle: PASS and FAIL stay 1 once they are. With COVERED,
	// NET is an abort operator, and one it decides isn't.
	struct Decided {
		SigBit pass, fail;
	};
	Decided decide(Net *net, SigBit token, bool covered = false)
	{
		int strength;
		net = unwrapped(net, strength);

		if (!covered && is_state(net)) {
			SigBit sig = state(net);
			return {ongoing(sva_and(token, sig)), ongoing(sva_and(token, sva_not(sig)))};
		}

		Instance *inst = net_to_ast_driver(net);

		if (is_sequence(net)) {
			SigBit accept, reject;
			parse_attempts(net, token, &accept, &reject);
			return {ongoing(accept), ongoing(reject)};
		}

		if (inst->Type() == PRIM_SVA_NOT) {
			Decided a = decide(inst->GetInput(), token);
			return {a.fail, a.pass};
		}

		if (inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_OR || inst->Type() == PRIM_SVA_IMPLIES || inst->Type() == PRIM_SVA_IFF) {
			Decided a = decide(inst->GetInput1(), token), b = decide(inst->GetInput2(), token);
			if (inst->Type() == PRIM_SVA_AND)
				return {sva_and(a.pass, b.pass), sva_or(a.fail, b.fail)};
			if (inst->Type() == PRIM_SVA_OR)
				return {sva_or(a.pass, b.pass), sva_and(a.fail, b.fail)};
			if (inst->Type() == PRIM_SVA_IMPLIES)
				return {sva_or(a.fail, b.pass), sva_and(a.pass, b.fail)};
			return {sva_or(sva_and(a.pass, b.pass), sva_and(a.fail, b.fail)), sva_or(sva_and(a.pass, b.fail), sva_and(a.fail, b.pass))};
		}

		if (inst->Type() == PRIM_SVA_IF) {
			SigBit cond = parse_expression(inst->GetInput3());
			Decided a = decide(inst->GetInput2(), sva_and(token, cond)), b = decide(inst->GetInput1(), sva_and(token, sva_not(cond)));
			return {sva_or(a.pass, b.pass), sva_or(a.fail, b.fail)};
		}

		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME) {
			int low, high;
			bool inf;
			parse_range(inst, low, high, inf);
			return decide(inst->GetInput(), delayed(token, low));
		}

		if ((is_implication(inst) || is_followed_by(inst)) && has_one_length(inst->GetInput1())) {
			SigBit match, none;
			parse_attempts(inst->GetInput1(), token, &match, &none);
			SigBit unmet = ongoing(none);
			Decided a = decide(inst->GetInput2(), delayed(match, step(inst)));
			return is_implication(inst) ? Decided{sva_or(unmet, a.pass), a.fail} : Decided{a.pass, sva_or(unmet, a.fail)};
		}

		if ((inst->Type() == PRIM_SVA_UNTIL || inst->Type() == PRIM_SVA_UNTIL_WITH) && is_state(inst->GetInput1()) &&
				is_state(inst->GetInput2())) {
			bool with = inst->Type() == PRIM_SVA_UNTIL_WITH;
			SigBit holds = state(inst->GetInput1()), until = state(inst->GetInput2());
			SigBit run = ongoing(token, sva_and(holds, sva_not(until)));
			return {ongoing(sva_and(run, with ? sva_and(until, holds) : until)),
					ongoing(sva_and(run, with ? sva_not(holds) : sva_and(sva_not(holds), sva_not(until))))};
		}

		bool always = inst->Type() == PRIM_SVA_ALWAYS || inst->Type() == PRIM_SVA_S_ALWAYS;
		if ((always || inst->Type() == PRIM_SVA_EVENTUALLY || inst->Type() == PRIM_SVA_S_EVENTUALLY) && is_state(inst->GetInput())) {
			int low, high;
			bool inf;
			parse_range(inst, low, high, inf);
			// whether any cycle so far, or any at all once the last is past, is the one that decides it
			SigBit sig = state(inst->GetInput()), decides = always ? sva_not(sig) : sig;
			SigBit now = delayed(token, low), found = sva_and(inf ? ongoing(now) : now, decides), last = now;
			for (int i = low; i < high && !inf; i++) {
				last = delayed(last);
				found = sva_or(found, sva_and(last, decides));
			}
			found = ongoing(found);
			SigBit none = inf ? SigBit(State::S0) : sva_and(ongoing(last), sva_not(found));
			return always ? Decided{none, found} : Decided{found, none};
		}

		if (is_abort(inst)) {
			// the condition decides it if the property isn't decided before, even if it is in the same cycle
			SigBit cond = abort_condition(inst);
			Decided a = decide(inst->GetInput2(), token);
			SigBit ended = ongoing(sva_and(sva_and(ongoing(token), cond), sva_not(delayed(sva_or(a.pass, a.fail)))));
			if (covered)
				return {sva_and(a.pass, sva_not(ended)), sva_and(a.fail, sva_not(ended))};
			if (inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_SYNC_ACCEPT_ON)
				return {sva_or(a.pass, ended), sva_and(a.fail, sva_not(ended))};
			return {sva_and(a.pass, sva_not(ended)), sva_or(a.fail, ended)};
		}

		parser_error(inst);
	}

	// Whether only a trace without an end violates some attempt at NET, which decide() reads, or with NEGATED at not NET
	bool is_endless(Net *net, bool negated)
	{
		int strength;
		net = unwrapped(net, strength);
		if (is_state(net))
			return false;
		if (is_sequence(net))
			return (strength > 0 || mode_cover) != negated && !is_bounded(net);

		Instance *inst = net_to_ast_driver(net);
		if (inst->Type() == PRIM_SVA_NOT)
			return is_endless(inst->GetInput(), !negated);
		if (inst->Type() == PRIM_SVA_IFF)
			return is_endless(inst->GetInput1(), false) || is_endless(inst->GetInput1(), true) || is_endless(inst->GetInput2(), false) ||
					is_endless(inst->GetInput2(), true);
		if (inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_OR || inst->Type() == PRIM_SVA_IMPLIES || inst->Type() == PRIM_SVA_IF)
			return is_endless(inst->GetInput1(), inst->Type() == PRIM_SVA_IMPLIES ? !negated : negated) || is_endless(inst->GetInput2(), negated);
		if (is_implication(inst) || is_followed_by(inst) || is_abort(inst))
			return is_endless(inst->GetInput2(), negated);
		if (inst->Type() == PRIM_SVA_UNTIL || inst->Type() == PRIM_SVA_UNTIL_WITH)
			return negated && !mode_cover;
		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME)
			return is_endless(inst->GetInput(), negated);

		bool always = inst->Type() == PRIM_SVA_ALWAYS || inst->Type() == PRIM_SVA_S_ALWAYS;
		if (always || inst->Type() == PRIM_SVA_EVENTUALLY || inst->Type() == PRIM_SVA_S_EVENTUALLY) {
			int low, high;
			bool inf;
			parse_range(inst, low, high, inf);
			return (inf && always == negated) || is_endless(inst->GetInput(), negated);
		}
		return true;
	}

	// The attempts at NET, or with NEGATED at not NET, that each of TOKENS, signals of one cycle each, starts: whether all that
	// were started are violated, and all of TOKENS' cycles are past
	SigBit all_violated(Net *net, const std::vector<std::pair<SigBit, SigBit>> &tokens, bool negated)
	{
		// more copies of it than this, one for each, aren't worth making
		if (tokens.size() > 64)
			parser_error(net_to_ast_driver(net));
		SigBit sig = State::S1;
		for (auto &[due, token] : tokens)
			sig = sva_and(sig, ongoing(sva_or(violates(net, sva_and(due, token), negated), sva_and(due, sva_not(token)))));
		return sig;
	}

	// 1 in a cycle by which an attempt at NET, or with NEGATED at not NET, that START starts is violated; with COVERED only by one that
	// isn't decided vacuously, as a cover is to be hit
	SigBit violates(Net *net, SigBit start, bool negated, bool covered = false)
	{
		int strength;
		net = unwrapped(net, strength);

		Instance *inst = net_to_ast_driver(net);
		Outcome outcome = negated ? Outcome::holds : Outcome::fails;
		covered = covered && may_be_vacuous(net, outcome);

		if (!covered && is_state(net)) {
			SigBit sig = state(net);
			return sva_and(start, negated ? sig : sva_not(sig));
		}

		// both violated, which for one not an expression is so of one attempt at a time
		auto both = [&](Net *a, bool not_a, Net *b, bool not_b) -> SigBit {
			for (int i = 0; i < 2; i++, std::swap(a, b), std::swap(not_a, not_b))
				if (is_state(a))
					return violates(b, violates(a, start, not_a), not_b);
			SigBit token = one_of(start, inst);
			return sva_and(ongoing(violates(a, token, not_a)), ongoing(violates(b, token, not_b)));
		};
		auto either = [&](Net *a, bool not_a, Net *b, bool not_b) -> SigBit {
			return sva_or(violates(a, start, not_a), violates(b, start, not_b));
		};

		if (covered) {
			if (inst->Type() == PRIM_SVA_AND || inst->Type() == PRIM_SVA_OR || inst->Type() == PRIM_SVA_IMPLIES) {
				Net *a = inst->GetInput1(), *b = inst->GetInput2();
				SigBit token = one_of(start, inst);
				auto met = [&](Net *side, bool by_not, bool by) { return ongoing(violates(side, token, by_not, by)); };
				// an implies holds or fails so only if its antecedent holds, neither of its sides vacuously
				if (inst->Type() == PRIM_SVA_IMPLIES)
					return sva_and(met(a, true, true), met(b, negated, true));
				// of the others it takes one side that isn't vacuous: where both must go one way, either of them
				if ((inst->Type() == PRIM_SVA_AND) == negated)
					return sva_or(sva_and(met(a, negated, true), met(b, negated, false)), sva_and(met(a, negated, false), met(b, negated, true)));
				// and where one side is enough, that one, or the other though it goes the other way
				auto one = [&](Net *side, Net *other) {
					return sva_or(met(side, negated, true), sva_and(met(side, negated, false), met(other, !negated, true)));
				};
				return sva_or(one(a, b), one(b, a));
			}
			if (is_abort(inst) && !may_be_vacuous(inst->GetInput2(), outcome) && !is_endless(net, negated)) {
				Decided a = decide(net, one_of(start, inst), true);
				return negated ? a.pass : a.fail;
			}
			if (inst->Type() != PRIM_SVA_NOT && inst->Type() != PRIM_SVA_IF && inst->Type() != PRIM_SVA_NEXTTIME &&
					inst->Type() != PRIM_SVA_S_NEXTTIME && !is_implication(inst) && !is_followed_by(inst))
				parser_error(inst);
		}

		if (is_and(inst) && !negated) {
			// strong() and weak() are of sequences, so what strength says is of each side
			if (strength != 0 && !(is_bounded(net)))
				parser_error(inst);
			return either(inst->GetInput1(), false, inst->GetInput2(), false);
		}
		if (is_and(inst) && mode_cover)
			return both(inst->GetInput1(), true, inst->GetInput2(), true);

		if (is_sequence(net)) {
			// a cover's is strong, and an assertion's weak, as IEEE 1800 has them; one with no end that must match, or that not
			// says must fail to, is violated only by an endless trace
			bool strong = strength > 0 || mode_cover;
			if (strong != negated && !is_bounded(net))
				parser_error(inst);
			SigBit sig;
			if (negated)
				parse_attempts(net, start, &sig, nullptr);
			else
				parse_attempts(net, start, nullptr, &sig);
			return sig;
		}

		if (inst->Type() == PRIM_SVA_NOT)
			return violates(inst->GetInput(), start, !negated, covered);

		if (inst->Type() == PRIM_SVA_AND)
			return negated ? both(inst->GetInput1(), true, inst->GetInput2(), true) : either(inst->GetInput1(), false, inst->GetInput2(), false);

		if (inst->Type() == PRIM_SVA_OR)
			return negated ? either(inst->GetInput1(), true, inst->GetInput2(), true) : both(inst->GetInput1(), false, inst->GetInput2(), false);

		if (inst->Type() == PRIM_SVA_IMPLIES)
			return negated ? either(inst->GetInput1(), false, inst->GetInput2(), true) : both(inst->GetInput1(), true, inst->GetInput2(), false);

		if (inst->Type() == PRIM_SVA_IFF) {
			// one holds and the other doesn't, or with NEGATED both do or neither
			Net *a = inst->GetInput1(), *b = inst->GetInput2();
			SigBit one = both(a, true, b, negated), other = both(a, false, b, !negated);
			return sva_or(one, other);
		}

		if (inst->Type() == PRIM_SVA_IF) {
			SigBit cond = parse_expression(inst->GetInput3());
			SigBit sig = violates(inst->GetInput2(), sva_and(start, cond), negated, covered);
			// with a false condition it holds vacuously if it has no else, and not if that's written as 1: there's no telling which
			if (covered && negated && is_lone_if(inst))
				parser_error(inst);
			return sva_or(sig, violates(inst->GetInput1(), sva_and(start, sva_not(cond)), negated, covered));
		}

		if (inst->Type() == PRIM_SVA_NEXTTIME || inst->Type() == PRIM_SVA_S_NEXTTIME) {
			int low, high;
			bool inf;
			parse_range(inst, low, high, inf);
			return violates(inst->GetInput(), delayed(start, low), negated, covered);
		}

		if (is_implication(inst) || is_followed_by(inst)) {
			if (is_state(inst->GetInput1())) {
				SigBit cond = state(inst->GetInput1());
				SigBit sig = violates(inst->GetInput2(), delayed(sva_and(start, cond), step(inst)), negated, covered);
				return is_implication(inst) == negated && !covered ? sva_or(sva_and(start, sva_not(cond)), sig) : sig;
			}
			// some match whose property is violated, for an implication, or with NEGATED for what's followed by it
			Net *antecedent = inst->GetInput1();
			if (is_sequence(antecedent) && (is_implication(inst) != negated || (covered && (negated || has_one_length(antecedent))))) {
				SigBit match;
				parse_attempts(antecedent, start, &match, nullptr);
				return violates(inst->GetInput2(), delayed(match, step(inst)), negated, covered);
			}
			// else every match's is, if there are any, one attempt's at a time
			if (!covered && is_sequence(antecedent) && is_bounded(antecedent)) {
				auto [least, most] = lengths(antecedent);
				SigBit match, none;
				if (least == most) {
					// an attempt has one match, or none
					parse_attempts(antecedent, start, &match, &none);
					return sva_or(none, violates(inst->GetInput2(), delayed(match, step(inst)), negated));
				}
				// which is known only once the longest is past, and accept_on must know of the cycle it's violated by
				if (abort_sig != State::S0)
					parser_error(inst);
				SigBit due = one_of(start, inst);
				parse_attempts(antecedent, due, &match, nullptr);
				std::vector<std::pair<SigBit, SigBit>> tokens;
				for (int i = most; i > 0; i--, due = delayed(due))
					tokens.emplace_back(delayed(due, step(inst)), delayed(match, step(inst)));
				return all_violated(inst->GetInput2(), tokens, negated);
			}
		}

		bool always = inst->Type() == PRIM_SVA_ALWAYS || inst->Type() == PRIM_SVA_S_ALWAYS;
		if (always || inst->Type() == PRIM_SVA_EVENTUALLY || inst->Type() == PRIM_SVA_S_EVENTUALLY) {
			int low, high;
			bool inf;
			parse_range(inst, low, high, inf);
			Net *body = unclocked(inst->GetInput());
			SigBit now = delayed(start, low), run = now;
			if (always != negated) {
				// violated in any of the cycles
				if (inf)
					return violates(body, ongoing(now), negated);
				for (int i = low; i < high; i++)
					run = sva_or(run, now = delayed(now));
				return violates(body, run, negated);
			}
			// violated in each of them, which if they have no end is so only of an endless trace
			if (inf)
				parser_error(inst);
			if (is_state(body)) {
				SigBit sig = violates(body, now, negated);
				for (int i = low; i < high; i++)
					sig = violates(body, delayed(sig), negated);
				return sig;
			}
			now = delayed(one_of(start, inst), low);
			std::vector<std::pair<SigBit, SigBit>> tokens;
			for (int i = low; i <= high; i++, now = delayed(now))
				tokens.emplace_back(now, now);
			return all_violated(body, tokens, negated);
		}

		if (!negated && (inst->Type() == PRIM_SVA_UNTIL || inst->Type() == PRIM_SVA_UNTIL_WITH) && is_state(inst->GetInput2())) {
			SigBit unended = sva_not(state(inst->GetInput2()));
			SigBit run = ongoing(start, unended);
			return violates(inst->GetInput1(), inst->Type() == PRIM_SVA_UNTIL ? sva_and(run, unended) : run, false);
		}

		// what it holds until comes: for a weak one that's all of it only for a cover, which takes a trace with an end
		bool strong_until = inst->Type() == PRIM_SVA_S_UNTIL || inst->Type() == PRIM_SVA_S_UNTIL_WITH;
		bool until_with = inst->Type() == PRIM_SVA_UNTIL_WITH || inst->Type() == PRIM_SVA_S_UNTIL_WITH;
		if (negated && (strong_until || (mode_cover && (until_with || inst->Type() == PRIM_SVA_UNTIL))) && is_state(inst->GetInput1())) {
			SigBit holds = state(inst->GetInput1());
			SigBit run = ongoing(start, holds);
			return violates(inst->GetInput2(), until_with ? sva_and(run, holds) : run, true);
		}

		if (!negated && (inst->Type() == PRIM_SVA_ACCEPT_ON || inst->Type() == PRIM_SVA_SYNC_ACCEPT_ON)) {
			SigBit outer = abort_sig;
			abort_sig = sva_or(abort_sig, abort_condition(inst));
			SigBit sig = unaborted(violates(inst->GetInput2(), unaborted(start), false));
			abort_sig = outer;
			return sig;
		}

		if (is_abort(inst)) {
			if (is_endless(net, negated))
				parser_error(inst);
			Decided a = decide(net, one_of(start, inst));
			return negated ? a.pass : a.fail;
		}

		parser_error(inst);
	}

	void import()
	{
		module = importer->module;
		netlist = root->Owner();

		int initial_cell_count = GetSize(module->cells_);
		int initial_wire_count = GetSize(module->wires_);
		int initial_connection_count = GetSize(module->connections_);

		if (verific_verbose)
			log("  importing SVA property at root cell %s (%s) at %s:%d.\n", root->Name(), root->View()->Owner()->Name(),
					LineFile::GetFileName(root->Linefile()), LineFile::GetLineNo(root->Linefile()));

		bool is_user_declared = root->IsUserDeclared();

		// FIXME
		if (!is_user_declared) {
			const char *name = root->Name();
			for (int i = 0; name[i]; i++) {
				if (i ? (name[i] < '0' || name[i] > '9') : (name[i] != 'i')) {
					is_user_declared = true;
					break;
				}
			}
		}

		RTLIL::IdString root_name = module->uniquify(importer->mode_names || is_user_declared ? module->twines().add(RTLIL::escape_id(root->Name())) : module->twines().add(NEW_ID));

		try
		{
			// parse SVA sequence into trigger signal

			clocking = VerificClocking(importer, root->GetInput(), true);
			SigBit accept_bit = State::S0, reject_bit = State::S0;

			if (clocking.body_net == nullptr)
			{
				if (clocking.clock_net != nullptr || clocking.enable_net != nullptr || clocking.disable_net != nullptr ||  clocking.cond_net != nullptr)
					parser_error(stringf("Failed to parse SVA clocking"), root);

				if (mode_assert || mode_assume) {
					reject_bit = module->Not(NEW_ID, parse_expression(root->GetInput()));
				} else {
					accept_bit = parse_expression(root->GetInput());
				}
			}
			else
			{
				Net *net = clocking.body_net;
				SigBit trig;

				if (eventually_property(net, trig))
				{
					SigBit sig_a, sig_en = trig;
					parse_property(net, &sig_a, nullptr);

					// add final FF stage

					SigBit sig_a_q, sig_en_q;

					if (clocking.body_net == nullptr) {
						sig_a_q = sig_a;
						sig_en_q = sig_en;
					} else {
						sig_a_q = module->addWire(NEW_ID);
						sig_en_q = module->addWire(NEW_ID);
						clocking.addDff(NEW_ID, sig_a, sig_a_q, State::S0);
						clocking.addDff(NEW_ID, sig_en, sig_en_q, State::S0);
					}

					// accept in disable case

					if (clocking.disable_sig != State::S0)
						sig_a_q = module->Or(NEW_ID, sig_a_q, clocking.disable_sig);

					// generate fair/live cell

					RTLIL::Cell *c = nullptr;

					if (mode_assert) c = module->addLive(root_name, sig_a_q, sig_en_q);
					if (mode_assume) c = module->addFair(root_name, sig_a_q, sig_en_q);

					if (c) importer->import_attributes(c->attributes, root);

					return;
				}
				else
				{
					// SILIMATE: what parse_property() can't read
					if (!mode_trigger && !is_basic_property(net)) {
						SigBit start = State::S1;
						if (clocking.cond_net != nullptr) {
							start = importer->net_map_at(clocking.cond_net);
							if (!clocking.cond_pol)
								start = module->Not(NEW_ID, start);
						}
						(mode_cover ? accept_bit : reject_bit) = violates(net, start, mode_cover, mode_cover);
					} else
					if (mode_assert || mode_assume) {
						parse_property(net, nullptr, &reject_bit);
					} else {
						parse_property(net, &accept_bit, nullptr);
					}
				}
			}

			if (mode_trigger)
			{
				module->connect(importer->net_map_at(root->GetOutput()), accept_bit);
			}
			else
			{
				SigBit sig_a = module->Not(NEW_ID, reject_bit);
				SigBit sig_en = module->Or(NEW_ID, accept_bit, reject_bit);

				// add final FF stage

				SigBit sig_a_q, sig_en_q;

				if (clocking.body_net == nullptr) {
					sig_a_q = sig_a;
					sig_en_q = sig_en;
				} else {
					sig_a_q = module->addWire(NEW_ID);
					sig_en_q = module->addWire(NEW_ID);
					clocking.addDff(NEW_ID, sig_a, sig_a_q, State::S0);
					clocking.addDff(NEW_ID, sig_en, sig_en_q, State::S0);
				}

				// generate assert/assume/cover cell

				RTLIL::Cell *c = nullptr;

				if (mode_assert) c = module->addAssert(root_name, sig_a_q, sig_en_q);
				if (mode_assume) c = module->addAssume(root_name, sig_a_q, sig_en_q);
				if (mode_cover) c = module->addCover(root_name, sig_a_q, sig_en_q);

				if (c) {
					c->set_bool_attribute(ID(keep));
					// SILIMATE
					if (async_abort)
						c->set_bool_attribute(ID(sva_async_abort));
					importer->import_attributes(c->attributes, root);
				}
			}
		}
		catch (ParserErrorException)
		{
			if (importer->mode_sva_continue) {

				std::vector<Cell *> remove_cells;
				pool<Wire *> remove_wires;

				for (int i = 0, end = GetSize(module->cells_) - initial_cell_count; i != end; ++i)
					remove_cells.push_back(module->cells_.element(i)->second);

				for (int i = 0, end = GetSize(module->wires_) - initial_wire_count; i != end; ++i)
					remove_wires.emplace(module->wires_.element(i)->second);

				for (auto cell : remove_cells)
					module->remove(cell);
				module->remove(remove_wires);

				module->connections_.resize(initial_connection_count);

				RTLIL::Cell *c = nullptr;

				if (mode_assert) c = module->addAssert(root_name, State::Sx, State::Sx);
				if (mode_assume) c = module->addAssume(root_name, State::Sx, State::Sx);
				if (mode_cover) c = module->addCover(root_name, State::Sx, State::Sx);

				if (c) {
					importer->import_attributes(c->attributes, root);
					c->set_bool_attribute(ID(unsupported_sva));
				}

				importer->num_sva_continue++;
			}
		}
	}
};

void verific_import_sva_assert(VerificImporter *importer, Instance *inst)
{
	VerificSvaImporter worker;
	worker.importer = importer;
	worker.root = inst;
	worker.mode_assert = true;
	worker.import();
}

void verific_import_sva_assume(VerificImporter *importer, Instance *inst)
{
	VerificSvaImporter worker;
	worker.importer = importer;
	worker.root = inst;
	worker.mode_assume = true;
	worker.import();
}

void verific_import_sva_cover(VerificImporter *importer, Instance *inst)
{
	VerificSvaImporter worker;
	worker.importer = importer;
	worker.root = inst;
	worker.mode_cover = true;
	worker.import();
}

void verific_import_sva_trigger(VerificImporter *importer, Instance *inst)
{
	VerificSvaImporter worker;
	worker.importer = importer;
	worker.root = inst;
	worker.mode_trigger = true;
	worker.import();
}

bool verific_is_sva_net(VerificImporter *importer, Verific::Net *net)
{
	VerificSvaImporter worker;
	worker.importer = importer;
	return worker.net_to_ast_driver(net) != nullptr;
}
#else
YOSYS_NAMESPACE_BEGIN
pool<int> verific_sva_prims = {};
#endif
YOSYS_NAMESPACE_END
