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

#include "frontends/verific/verific.h"

#ifdef VERIFIC_NAMESPACE
using namespace Verific;
#endif

YOSYS_NAMESPACE_BEGIN

// SILIMATE: the importer's errors throw under verific_import()'s throw_errors (verific.h)
#define log_error verific_import_error

struct VerificExtNets
{
	int portname_cnt = 0;
	bool route_all_refs = false; // SILIMATE: VerificImportOptions::route_all_refs
	pool<Netlist*> visited; // SILIMATE

	// a map from Net to the same Net one level up in the design hierarchy
	std::map<Net*, Net*> net_level_up_drive_up;
	std::map<Net*, Net*> net_level_up_drive_down;

	Net *route_up(Net *net, bool drive_up, Net *final_net = nullptr)
	{
		auto &net_level_up = drive_up ? net_level_up_drive_up : net_level_up_drive_down;

		if (net_level_up.count(net) == 0)
		{
			Netlist *nl = net->Owner();

			// Simply return if Netlist is not unique
			log_assert(nl->NumOfRefs() == 1);

			Instance *up_inst = (Instance*)nl->GetReferences()->GetLast();
			Netlist *up_nl = up_inst->Owner();

			// create new Port
			string name = stringf("___extnets_%d", portname_cnt++);
			Port *new_port = new Port(name.c_str(), drive_up ? DIR_OUT : DIR_IN);
			nl->Add(new_port);
			if (drive_up)
				nl->Buf(net)->Connect(new_port);
			else {
				// SILIMATE: an input port drives net through the buffer, not the other way round
				Net *port_net = new Net(name.c_str());
				nl->Add(port_net);
				port_net->Connect(new_port);
				nl->Buf(port_net, 0, net);
			}

			// create new Net in up Netlist
			Net *new_net = final_net;
			if (new_net == nullptr || new_net->Owner() != up_nl) {
				new_net = new Net(name.c_str());
				up_nl->Add(new_net);
			}
			up_inst->Connect(new_port, new_net);

			net_level_up[net] = new_net;
		}

		return net_level_up.at(net);
	}

	Net *route_up(Net *net, bool drive_up, Netlist *dest, Net *final_net = nullptr)
	{
		while (net->Owner() != dest)
			net = route_up(net, drive_up, final_net);
		if (final_net != nullptr)
			log_assert(net == final_net);
		return net;
	}

	Netlist *find_common_ancestor(Netlist *A, Netlist *B)
	{
		std::set<Netlist*> ancestors_of_A;

		Netlist *cursor = A;
		while (1) {
			ancestors_of_A.insert(cursor);
			if (cursor->NumOfRefs() != 1)
				break;
			cursor = ((Instance*)cursor->GetReferences()->GetLast())->Owner();
		}

		cursor = B;
		while (1) {
			if (ancestors_of_A.count(cursor))
				return cursor;
			if (cursor->NumOfRefs() != 1)
				break;
			cursor = ((Instance*)cursor->GetReferences()->GetLast())->Owner();
		}

		return nullptr;
	}

	// Handles the case where a net belongs to an external package or global scope
	// (i.e., there is no common ancestor in the design hierarchy). Creates a fresh
	// local net in `nl` and disconnects it from the original package/global net.
	// For reads the new net will be undriven; writes will not be propagated back
	// to the package/global object.
	Net *localize_external_package_net(Netlist *nl, Net *net, Port *port, bool reads)
	{
		string name = stringf("___extnets_%d", portname_cnt++);
		Net *new_net = new Net(name.c_str());
		nl->Add(new_net);

		if (reads)
			log_warning("Localizing external package/global net reference '%s.%s' on %s.%s; "
					"reads from the package/global object will return an undriven (floating) value.\n",
					get_full_netlist_name(net->Owner()).c_str(), net->Name(),
					get_full_netlist_name(nl).c_str(), port->Name());
		else
			log_warning("Localizing external package/global net reference '%s.%s' on %s.%s; "
					"writes to the package/global object are not propagated.\n",
					get_full_netlist_name(net->Owner()).c_str(), net->Name(),
					get_full_netlist_name(nl).c_str(), port->Name());

		return new_net;
	}

	// SILIMATE: whether every instance path up from nl passes through ancestor
	bool all_paths_reach(Netlist *nl, Netlist *ancestor, dict<Netlist*, bool> &memo)
	{
		if (nl == ancestor)
			return true;
		if (nl->NumOfRefs() == 0)
			return false;
		auto it = memo.find(nl);
		if (it != memo.end())
			return it->second;
		bool reach = true;
		SetIter si;
		Instance *inst;
		FOREACH_SET_ITEM(nl->GetReferences(), si, &inst)
			reach = reach && all_paths_reach(inst->Owner(), ancestor, memo);
		return memo[nl] = reach;
	}

	// SILIMATE: a new net in nl carrying ca_net, through a port added on every instance path from
	// ca_net's netlist down to nl
	std::map<std::tuple<Net*, Netlist*, bool>, Net*> routed_down;
	Net *route_down(Net *ca_net, Netlist *nl, bool drive_up)
	{
		if (nl == ca_net->Owner())
			return ca_net;
		Net *&net = routed_down[{ca_net, nl, drive_up}];
		if (net == nullptr) {
			string name = stringf("___extnets_%d", portname_cnt++);
			Port *port = new Port(name.c_str(), drive_up ? DIR_OUT : DIR_IN);
			nl->Add(port);
			net = new Net(name.c_str());
			nl->Add(net);
			net->Connect(port);
			SetIter si;
			Instance *inst;
			FOREACH_SET_ITEM(nl->GetReferences(), si, &inst)
				inst->Connect(port, route_down(ca_net, inst->Owner(), drive_up));
		}
		return net;
	}

	// SILIMATE: route a reference from nl to net through every instance path, for when nl or one
	// of its parents is instantiated more than once; null if no netlist above net's is on them all
	Net *route_all_paths(Netlist *nl, Net *net, bool reads)
	{
		Netlist *ca_nl = net->Owner();
		while (true) {
			dict<Netlist*, bool> memo;
			if (all_paths_reach(nl, ca_nl, memo))
				return route_down(route_up(net, reads, ca_nl), nl, !reads);
			if (ca_nl->NumOfRefs() != 1)
				return nullptr;
			ca_nl = ((Instance*)ca_nl->GetReferences()->GetLast())->Owner();
		}
	}

	void run(Netlist *nl)
	{
		// SILIMATE: the first visit fixes nl and everything below it, so a visit through another
		// instance path would find nothing to do
		if (!visited.insert(nl).second)
			return;

		MapIter mi, mi2;
		Instance *inst;
		PortRef *pr;

		vector<tuple<Instance*, Port*, Net*>> todo_connect;

		FOREACH_INSTANCE_OF_NETLIST(nl, mi, inst)
			run(inst->View());

		// SILIMATE: a port that is the referenced net itself
		if (route_all_refs) {
			Port *port;
			vector<Port*> ext_ports;
			FOREACH_PORT_OF_NETLIST(nl, mi, port)
				if (port->GetNet() && port->GetNet()->IsExternalTo(nl))
					ext_ports.push_back(port);
			for (auto port : ext_ports) {
				Net *net = port->GetNet();
				Net *new_net = route_all_paths(nl, net, !port->IsInput());
				if (new_net == nullptr)
					new_net = localize_external_package_net(nl, net, port, !port->IsInput());
				net->Disconnect(port);
				new_net->Connect(port);
			}
		}

		FOREACH_INSTANCE_OF_NETLIST(nl, mi, inst)
		FOREACH_PORTREF_OF_INST(inst, mi2, pr)
		{
			Port *port = pr->GetPort();
			Net *net = pr->GetNet();

			if (!net->IsExternalTo(nl))
				continue;

			if (verific_verbose)
				log("Fixing external net reference on port %s.%s.%s:\n", get_full_netlist_name(nl), inst->Name(), port->Name());

			Netlist *ext_nl = net->Owner();

			if (verific_verbose)
				log(" external net owner: %s\n", get_full_netlist_name(ext_nl));

			Netlist *ca_nl = find_common_ancestor(nl, ext_nl);

			if (ca_nl == nullptr) {
				Net *new_net = route_all_refs ? route_all_paths(nl, net, !port->IsOutput()) : nullptr;
				if (new_net != nullptr) {
					if (verific_verbose)
						log(" routed through every instance path: %s\n", new_net->Name());
				} else {
					new_net = localize_external_package_net(nl, net, port, port->IsInput());
					if (verific_verbose)
						log(" localized external package/global net: %s\n", new_net->Name());
				}
				todo_connect.push_back(tuple<Instance*, Port*, Net*>(inst, port, new_net));
				continue;
			}

			if (verific_verbose)
				log(" common ancestor: %s\n", get_full_netlist_name(ca_nl));

			Net *ca_net = route_up(net, !port->IsOutput(), ca_nl);
			Net *new_net = ca_net;

			if (ca_nl != nl)
			{
				if (verific_verbose)
					log(" net in common ancestor: %s\n", ca_net->Name());

				string name = stringf("___extnets_%d", portname_cnt++);
				new_net = new Net(name.c_str());
				nl->Add(new_net);

				Net *n = route_up(new_net, port->IsOutput(), ca_nl, ca_net);
				log_assert(n == ca_net);
			}

			if (verific_verbose)
				log(" new local net: %s\n", new_net->Name());

			log_assert(!new_net->IsExternalTo(nl));
			todo_connect.push_back(tuple<Instance*, Port*, Net*>(inst, port, new_net));
		}

		for (auto it : todo_connect) {
			get<0>(it)->Disconnect(get<1>(it));
			get<0>(it)->Connect(get<1>(it), get<2>(it));
		}
	}
};

void verific_extnets(const std::map<std::string,Netlist*> &nl_todo, bool route_all_refs)
{
	VerificExtNets worker;
	worker.route_all_refs = route_all_refs;
	for (auto nl : nl_todo)
		worker.run(nl.second);
}

YOSYS_NAMESPACE_END
