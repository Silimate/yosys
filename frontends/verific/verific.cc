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
#include "kernel/sigtools.h"
#include "kernel/celltypes.h"
#include "kernel/json.h"
#include "kernel/log.h"
#include "kernel/utils.h"
#include "libs/sha1/sha1.h"
#include <set>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

#ifndef _WIN32
#  include <unistd.h>
#  include <dirent.h>
#endif

#include "frontends/verific/verific.h"

USING_YOSYS_NAMESPACE

#ifdef YOSYS_ENABLE_VERIFIC

#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Woverloaded-virtual"
#endif

#include "Array.h"
#include "RuntimeFlags.h"
#include "Set.h"
#ifdef VERIFIC_HIER_TREE_SUPPORT
#include "hier_tree.h"
#endif

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
#include "veri_file.h"
#include "VeriModule.h"
#include "VeriWrite.h"
#include "VeriLibrary.h"
#include "VeriExpression.h"
#include "VeriScope.h"
#include "VeriId.h"
#include "VeriModuleItem.h"
#include "VeriVisitor.h"
#include "VeriBaseValue_Stat.h" // SILIMATE
#endif

#ifdef VERIFIC_VHDL_SUPPORT
#include "vhdl_file.h"
#include "VhdlIdDef.h"
#include "VhdlUnits.h"
#include "NameSpace.h"
#endif

#ifdef VERIFIC_EDIF_SUPPORT
#include "edif_file.h"
#endif

#ifdef VERIFIC_LIBERTY_SUPPORT
#include "synlib_file.h"
#include "SynlibGroup.h"
#endif

#ifdef VERIFIC_UPF_SUPPORT
#include "upf_file.h"
#include "UpfRuntimeFlags.h"
#endif

#include "VerificStream.h"
#include "FileSystem.h"

#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
#include "VerificExtensions.h"
#endif

#ifdef YOSYSHQ_VERIFIC_API_VERSION
#if YOSYSHQ_VERIFIC_API_VERSION < 20230901
#  error "Please update your version of YosysHQ flavored Verific."
#endif
#endif

#if !defined(VERIFIC_VHDL_SUPPORT) && !defined(VERIFIC_SYSTEMVERILOG_SUPPORT)
#error "At least one of HDL languages must be enabled."
#endif

#ifdef __clang__
#pragma clang diagnostic pop
#endif

#ifdef VERIFIC_NAMESPACE
using namespace Verific;
#endif

#endif

#ifdef YOSYS_ENABLE_VERIFIC
YOSYS_NAMESPACE_BEGIN

// SILIMATE: the importer's errors throw under verific_import()'s throw_errors (verific.h), up to
// the #undef after verific_import()
#define log_error verific_import_error
#define log_cmd_error verific_import_cmd_error

int verific_verbose;
bool verific_import_pending;
string verific_error_msg;
int verific_sva_fsm_limit;
bool verific_opt; // SILIMATE: enable Verific optimizations
bool verific_no_split_complex_ports; // SILIMATE: disable splitting of all complex ports (structs + arrays)
bool verific_no_split_struct_ports; // SILIMATE: keep struct/record ports flat
bool verific_no_split_array_ports; // SILIMATE: keep multi-dimensional array ports flat
bool verific_import_throw; // SILIMATE

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
vector<string> verific_incdirs, verific_libdirs, verific_libexts;

// SILIMATE: "<module>.<signal>" entries to treat as if annotated with (* force_ram *)
vector<string> verific_force_ram_signals;

// SILIMATE: module names to elaborate as blackboxes (keep ports, skip body)
static pool<std::string> verific_compile_as_blackbox;
static int verific_promote_params_min; // SILIMATE: see param_ports.cc
int verific_promote_params(const Array *veri_modules, const Array *vhdl_units, const Map *parameters, int min_variants);
int verific_resolve_class_type_params(); // SILIMATE: see class_type_params.cc

static unsigned compile_as_blackbox_cb(const char *module_name)
{
	return module_name && verific_compile_as_blackbox.count(module_name);
}

// SILIMATE: stamp the force_ram attribute onto the registered signals.
static void apply_force_ram_signals(const char *work)
{
	for (auto &entry : verific_force_ram_signals) {
		// Validation
		size_t dot = entry.find('.');
		if (dot == std::string::npos || dot == 0 || dot + 1 == entry.size()) {
			log_warning("-force-ram entry '%s' is not of the form <module>.<signal> required.\n", entry.c_str());
			continue;
		}
		// Extract module and signal name
		std::string module_name = entry.substr(0, dot);
		std::string signal_name = entry.substr(dot + 1);
		// Find module and signal from the design
		VeriModule *veri_module = veri_file::GetModule(module_name.c_str(), 1, work);
		if (!veri_module) {
			log_warning("-force-ram: module '%s' not found.\n", module_name.c_str());
			continue;
		}
		VeriScope *scope = veri_module ? veri_module->GetScope() : nullptr;
		VeriIdDef *id = scope ? scope->FindLocal(signal_name.c_str()) : nullptr;
		if (!id) {
			log_warning("-force-ram: signal '%s' not found in module '%s'.\n",
			            signal_name.c_str(), module_name.c_str());
			continue;
		}
		// Add force_ram attribute if not already present
		if (!id->GetAttribute("force_ram")) {
			id->AddAttribute("force_ram", nullptr);
			log("Added force_ram attribute to signal '%s' in module '%s'.\n",
			         signal_name.c_str(), module_name.c_str());
		}
	}
}

static void dump_verific_file_closure(const char *output_path, Array *file_names)
{
	std::set<std::string> seen;
	Json::array files_json;
	auto add_file = [&](const char *path) {
		if (!path) return;
		char *abs_name = FileSystem::Convert2AbsolutePath(path, 1);
		if (abs_name && seen.insert(abs_name).second)
			files_json.push_back(std::string(abs_name));
		Strings::free(abs_name); // null-safe
	};

	unsigned i;
	char *file_name;
	FOREACH_ARRAY_ITEM(file_names, i, file_name)
		add_file(file_name);

	MapIter mi;
	VeriModule *veri_module;
	FOREACH_VERILOG_MODULE(mi, veri_module)
		add_file(LineFile::GetFileName(veri_module->Linefile()));

	const Map *included_files = veri_file::GetIncludedFiles();
	if (included_files) {
		char *included_file;
		verific_uintptr included_from;
		FOREACH_MAP_ITEM(included_files, mi, &included_file, &included_from)
			add_file(included_file);
	}

	PrettyJson json;
	if (!json.write_to_file(output_path))
		log_cmd_error("Cannot write file closure '%s'.\n", output_path);
	json.begin_object();
	json.entry_json("files", Json(files_json));
	json.end_object();
}

// SILIMATE: the modules a parse tree instantiates, in any generate branch
struct VerificInstantiatedModules : public VeriVisitor
{
	std::set<std::string> names;
	void VERI_VISIT(VeriModuleInstantiation, node) override
	{
		if (const char *name = node.GetModuleName())
			names.insert(name);
	}
};

// SILIMATE: write each analyzed module's file, ports and instantiated modules, unelaborated
static void dump_verific_modules(const char *output_path)
{
	PrettyJson json;
	if (!json.write_to_file(output_path))
		log_cmd_error("Cannot write modules '%s'.\n", output_path);
	json.begin_object();
	MapIter mi;
	VeriModule *veri_module;
	FOREACH_VERILOG_MODULE(mi, veri_module) {
		if (veri_module->GetClassId() != ID_VERIMODULE)
			continue; // packages, interfaces, primitives, ...
		Json::array ports;
		unsigned i;
		VeriIdDef *port;
		FOREACH_ARRAY_ITEM(veri_module->GetPorts(), i, port)
			if (port && port->Name())
				ports.push_back(std::string(port->Name()));
		VerificInstantiatedModules instances;
		veri_module->Accept(instances);
		const char *file = LineFile::GetFileName(veri_module->Linefile());
		json.entry_json(veri_module->GetName(), Json::object{
			{"file", file ? file : ""},
			{"ports", ports},
			{"instances", Json::array(instances.names.begin(), instances.names.end())},
		});
	}
	json.end_object();
}

// SILIMATE: write a module's port declarations, unelaborated, so they compile on their own; see
// "verific -dump-ports"
struct VerificPortWriter
{
	// A declaration's type: its keyword or inline body, and its packed and unpacked dimensions
	struct Type {
		std::string core, packed, unpacked;
	};

	std::vector<VeriTreeNode *> declarations;
	pool<VeriTreeNode *> listed;

	static std::string join(std::initializer_list<std::string> words)
	{
		std::string out;
		for (auto &word : words)
			if (!word.empty())
				out += (out.empty() ? "" : " ") + word;
		return out;
	}

	static std::string identifier(const char *name)
	{
		std::ostringstream out;
		VeriTreeNode::PrintIdentifier(out, name);
		return out.str();
	}

	static std::string token(unsigned id)
	{
		return id ? VeriTreeNode::PrintToken(id) : "";
	}

	static std::string where(VeriTreeNode *node)
	{
		linefile_type linefile = node ? node->Linefile() : nullptr;
		return linefile ? stringf("%s:%d", LineFile::GetFileName(linefile), LineFile::GetLineNo(linefile)) : "?";
	}

	static std::string bound(VeriExpression *expr)
	{
		VeriBaseValue *value = expr->StaticEvaluate(0, nullptr);
		if (!value || value->HasXZ() || value->Type() == VeriBaseValue::REAL) {
			delete value;
			log_cmd_error("Cannot evaluate the dimension at %s.\n", where(expr).c_str());
		}
		std::string out = std::to_string(value->Get64bitInteger());
		delete value;
		return out;
	}

	static std::string dims(VeriRange *range)
	{
		std::string out;
		for (; range; range = range->GetNext()) {
			if (!range->GetLeft())
				log_cmd_error("The dimension at %s has no bound.\n", where(range).c_str());
			out += "[" + bound(range->GetLeft()) + (range->GetRight() ? ":" + bound(range->GetRight()) : "") + "]";
		}
		return out;
	}

	// Whether named type `data_type` can be written as what it names: not an enum, a class or an
	// unpacked struct or union, nor a packed one with an unnamed enum member, as a type of the same
	// shape but another declaration doesn't connect to one of those
	static bool writable_inline(VeriDataType *data_type, bool member = false)
	{
		VeriDataType *base = data_type ? data_type->GetBaseDataType() : nullptr;
		if (!base || base->IsClassType())
			return false;
		if (base->IsEnum())
			return member && data_type->IsTypeRef();
		if (!base->IsStructUnionType())
			return true;
		if (!base->IsPacked())
			return member && data_type->IsTypeRef();
		unsigned i;
		VeriModuleItem *decl;
		FOREACH_ARRAY_ITEM(base->GetDecls(), i, decl)
			if (!writable_inline(decl->GetDataType(), true))
				return false;
		return true;
	}

	// The package declaring `id`; the compilation unit, if it declares it there
	static VeriModule *declaring(VeriIdDef *id)
	{
		MapIter li, mi;
		VeriLibrary *library;
		VeriModule *unit;
		FOREACH_VERILOG_LIBRARY(li, library)
			FOREACH_VERILOG_MODULE_IN_LIBRARY(library, mi, unit)
				if (unit->IsPackage() && unit->GetScope() && unit->GetScope()->FindLocal(id->Name()) == id)
					return unit;
		return nullptr;
	}

	// List package or interface `unit` after the packages it uses and the interfaces it instantiates.
	// The compilation unit, which every unit uses, is listed only from qualified(), and then whole,
	// since which of its items a type needs isn't tracked
	void list(VeriModule *unit)
	{
		if (listed.count(unit))
			return;
		listed.insert(unit);
		VerificInstantiatedModules instances;
		unit->Accept(instances);
		for (auto &name : instances.names) {
			VeriModule *instance = veri_file::GetModule(name.c_str(), 1, unit->GetLibrary()->GetName());
			if (instance && instance->IsInterface())
				list(instance);
		}
		SetIter si;
		VeriScope *used;
		if (unit->GetScope() && unit->GetScope()->GetUsing())
			FOREACH_SET_ITEM(unit->GetScope()->GetUsing(), si, &used) {
				VeriModule *package = used->GetOwner() && used->GetOwner()->IsPackage() ? used->GetOwner()->GetModule() : nullptr;
				if (package && !package->IsRootModule())
					list(package);
			}
		if (!unit->IsRootModule()) {
			declarations.push_back(unit);
			return;
		}
		unsigned i;
		VeriModuleItem *item;
		FOREACH_ARRAY_ITEM(unit->GetModuleItems(), i, item)
			if (item)
				declarations.push_back(item);
	}

	// The name of type `id` outside the design: <package>::<id>, or <id> for the compilation unit's;
	// lists what declares it
	std::string qualified(VeriIdDef *id)
	{
		VeriModule *unit = declaring(id);
		if (!unit)
			log_cmd_error("Cannot find where type '%s' is declared.\n", id->Name());
		list(unit);
		return unit->IsRootModule() ? identifier(id->Name()) : identifier(unit->Name()) + "::" + identifier(id->Name());
	}

	Type type(VeriDataType *data_type)
	{
		if (!data_type)
			return {};
		if (data_type->IsTypeRef())
			return named(data_type);
		if (data_type->IsNetDataType()) {
			// Its dimensions are its data type's
			Type of = type(data_type->GetDataType());
			return {join({token(data_type->GetType()), of.core}), of.packed, of.unpacked};
		}
		std::string sign = token(data_type->GetSigning());
		if (data_type->IsStructUnionType()) {
			if (!data_type->IsPacked())
				log_cmd_error("The unpacked struct or union at %s has no name.\n", where(data_type).c_str());
			std::string body = join({data_type->IsUnionType() ? "union" : "struct", "packed", sign}) + " {";
			unsigned i, j;
			VeriModuleItem *decl;
			VeriIdDef *member;
			FOREACH_ARRAY_ITEM(data_type->GetDecls(), i, decl) {
				Type of = type(decl->GetDataType());
				FOREACH_ARRAY_ITEM(decl->GetIds(), j, member)
					body += " " + join({of.core, of.packed, identifier(member->Name())}) + ";";
			}
			return {body + " }", dims(data_type->GetDimensions()), ""};
		}
		if (data_type->IsEnum())
			log_cmd_error("The enum at %s has no name.\n", where(data_type).c_str());
		return {join({token(data_type->GetType()), sign}),
				dims(data_type->GetDimensions()), ""};
	}

	Type named(VeriDataType *ref)
	{
		VeriIdDef *id = ref->GetTypeName() ? ref->GetTypeName()->GetId() : nullptr;
		if (!id)
			log_cmd_error("Cannot resolve the type at %s.\n", where(ref).c_str());
		std::string packed = dims(ref->GetDimensions());
		// A type parameter stands for its default, which -chparam can't set
		if (!id->IsParam() && !writable_inline(ref))
			return {qualified(id), packed, ""};
		Type of = type(id->GetDataType());
		return {of.core, packed + of.packed, dims(id->GetDimensions()) + of.unpacked};
	}

	// Declaration `node` as its source writes it, else as Verific prints it: where a directive or
	// macro is, which would compile differently apart from the design
	static std::string text(VeriTreeNode *node)
	{
		std::string out;
#ifdef VERIFIC_LINEFILE_INCLUDES_COLUMNS
		linefile_type from = node->StartingLinefile(), to = node->EndingLinefile();
		std::ifstream file(LineFile::GetFileName(from));
		std::string line;
		for (unsigned n = 1; std::getline(file, line) && n <= to->GetRightLine(); n++) {
			if (n < from->GetLeftLine())
				continue;
			unsigned start = n == from->GetLeftLine() ? from->GetLeftCol() - 1 : 0;
			unsigned stop = n == to->GetRightLine() ? to->GetRightCol() - 1 : line.size();
			out += line.substr(start, stop - start) + (n == to->GetRightLine() ? "" : "\n");
		}
#endif
		if (!out.empty() && out.find('`') == std::string::npos)
			return out;
		std::ostringstream printed;
		node->PrettyPrint(printed, 0);
		return printed.str();
	}

	// Names are escaped where they are keywords of SystemVerilog, whatever was analyzed last
	struct SystemVerilog {
		unsigned mode = veri_file::GetAnalysisMode();
		SystemVerilog() { veri_file::SetAnalysisMode(veri_file::SYSTEM_VERILOG); }
		~SystemVerilog() { veri_file::SetAnalysisMode(mode); }
	};

	void write(VeriModule *module, const char *filename)
	{
		SystemVerilog system_verilog;
		if (module->IsPackage() || module->IsInterface() || module->IsConfiguration())
			log_cmd_error("'%s' is not a module.\n", module->Name());
		// Each port must be declared under its own name: Verific types a renamed port (.q(x)) or an
		// expression port (x[1:0]) from the expression, which isn't written
		unsigned i;
		VeriExpression *connect;
		FOREACH_ARRAY_ITEM(module->GetPortConnects(), i, connect)
			if (!connect || (connect->GetClassId() != ID_VERIANSIPORTDECL && !connect->IsIdRef()))
				log_cmd_error("The port at %s isn't a declaration of its own.\n", where(connect).c_str());
		Json::array ports;
		VeriIdDef *port;
		FOREACH_ARRAY_ITEM(module->GetPorts(), i, port) {
			if (port->IsNamedPort())
				log_cmd_error("The port at %s isn't a declaration of its own.\n", where(port).c_str());
			std::string name = identifier(port->Name()) + dims(port->GetDimensions());
			// Elaboration resolves an interface port's type: written as declared, its interface listed
			if (port->IsInterfacePort()) {
				if (port->IsGenericInterfacePort() || !port->GetDataType())
					log_cmd_error("Port '%s' has no interface type of its own.\n", port->Name());
				VeriName *type_name = port->GetDataType()->GetTypeName();
				VeriName *interface_name = type_name && type_name->GetPrefix() ? type_name->GetPrefix() : type_name;
				VeriModule *unit = interface_name ? veri_file::GetModule(interface_name->GetName(), 1, module->GetLibrary()->GetName()) : nullptr;
				if (!unit)
					log_cmd_error("Cannot find the interface of port '%s'.\n", port->Name());
				list(unit);
				std::ostringstream written;
				port->GetDataType()->PrintTypeWithoutDim(written);
				ports.push_back(join({written.str(), name}));
				continue;
			}
			Type of = type(port->GetDataType());
			ports.push_back(join({token(port->Dir()), of.core, of.packed,
					name + of.unpacked}));
		}
		Json::array texts;
		for (auto node : declarations)
			texts.push_back(text(node));
		PrettyJson json;
		if (!json.write_to_file(filename))
			log_cmd_error("Cannot open '%s' for writing.\n", filename);
		json.begin_object();
		json.entry_json("ports", Json(ports));
		json.entry_json("declarations", Json(texts));
		json.end_object();
	}
};

// SILIMATE: sets module parameters while the ports are written, and puts their defaults back when
// destroyed, even on an error, as later commands read the same parse tree
struct VerificParamOverrides
{
	std::vector<std::pair<VeriIdDef *, VeriExpression *>> defaults;

	void set(VeriModule *module, const std::string &name, const std::string &value)
	{
		VeriIdDef *id = module->GetScope() ? module->GetScope()->FindLocal(name.c_str()) : nullptr;
		if (!id || !id->IsParam() || id->IsLocalParam() || id->IsType())
			log_cmd_error("Module '%s' has no parameter '%s' that -chparam can set.\n", module->Name(), name.c_str());
		VeriExpression *expr = veri_file::AnalyzeExpr(value.c_str(), veri_file::SYSTEM_VERILOG, 0, module->GetScope());
		if (!expr)
			log_cmd_error("Cannot read '%s' as a value of parameter '%s'.\n", value.c_str(), name.c_str());
		defaults.emplace_back(id, id->TakeInitialValue());
		id->SetInitialValue(expr);
	}

	~VerificParamOverrides()
	{
		for (auto it = defaults.rbegin(); it != defaults.rend(); ++it) {
			delete it->first->TakeInitialValue();
			it->first->SetInitialValue(it->second);
		}
	}
};

// SILIMATE: writes the type a type parameter resolved to, from its TypeRange alone, as SystemVerilog
// that compiles in any scope: {"type": <packed type>, "unpacked": <unpacked dimensions>}, to declare
// as "typedef <type> T <unpacked>;", or {"why": <what it is>} for a type it can't write that way.
// An enum is written as its base type, as an enum written out would declare its literals again.
// Known limits, of types no synthesizable port has: a queue, dynamic or associative array has the
// TypeRange of an unpacked [0:0], a typedef of an event that of a logic, and a tagged union that of
// a plain union, as which it is written
struct VerificTypeWriter
{
	std::string why;

	std::string refuse(const std::string &reason)
	{
		if (why.empty())
			why = reason;
		return "";
	}

	static std::string range(const TypeRange *tr)
	{
		return stringf("[%d:%d]", tr->LeftRangeBound(), tr->RightRangeBound());
	}

	// The range of an enum's base type or of an integral scalar. A scalar's TypeRange is named after
	// its typedef, so only a built-in integral keyword proves it integral, unless it is `integral`:
	// in a packed struct, union or array, where it is integral anyway. Else a type of 0, 32 or 64
	// bits may be a string, a real, a chandle or a class handle
	std::string bits(const TypeRange *tr, bool integral)
	{
		if (tr->IsTypeEnum())
			return tr->HasBaseIndex() || tr->LeftRangeBound() != tr->RightRangeBound() ? range(tr) : "";
		static const pool<std::string> keywords = {"logic", "bit", "reg", "byte", "shortint", "int", "integer", "longint", "time"};
		static const pool<std::string> others = {"real", "shortreal", "realtime", "string", "event", "chandle"};
		std::string name = tr->GetTypeName() ? tr->GetTypeName() : "";
		int width = tr->LeftRangeBound() - tr->RightRangeBound() + 1;
		if (others.count(name))
			return refuse("type " + name);
		if (!integral && !keywords.count(name) && (width < 1 || width == 32 || width == 64))
			return refuse(stringf("type %s, which may not be integral", name.c_str()));
		return width > 1 ? range(tr) : "";
	}

	std::string aggregate(const TypeRange *tr)
	{
		bool packed = tr->IsPackedDimensionRange();
		std::string body = VerificPortWriter::join({tr->IsTypeVerilogUnion() ? "union" : "struct",
				packed ? "packed" : "", tr->IsRangeSigned() ? "signed" : ""}) + " {";
		MapIter mi;
		const char *name;
		TypeRange *member;
		FOREACH_MAP_ITEM(tr->GetElementTypeRangeMap(), mi, &name, &member) {
			std::string unpacked;
			std::string member_type = type(member, unpacked, packed);
			body += " " + VerificPortWriter::join({member_type, VerificPortWriter::identifier(name) + unpacked}) + ";";
		}
		return body + " }";
	}

	// The packed type of `tr`, its unpacked dimensions appended to `unpacked`; `integral` in a packed
	// struct or union
	std::string type(const TypeRange *tr, std::string &unpacked, bool integral = false)
	{
		std::string packed;
		std::vector<bool> signs; // of each packed level, outermost first
		for (; tr && tr->IsTypeArray(); tr = tr->GetNext())
			if (tr->IsPackedDimensionRange()) {
				packed += range(tr);
				signs.push_back(tr->IsRangeSigned());
			} else
				unpacked += range(tr);
		if (!tr)
			return refuse("a type of another kind");
		// A struct or union carries its own signing, which a packed array of it doesn't take
		if (tr->IsTypeVerilogStructure() || tr->IsTypeVerilogUnion())
			return VerificPortWriter::join({aggregate(tr), packed});
		if (!tr->IsTypeScalar() && !tr->IsTypeEnum())
			return refuse("an interface or a type of another kind");
		std::string own = bits(tr, integral || !packed.empty());
		signs.push_back(tr->IsRangeSigned());
		// Written as logic, only the whole can be signed: its outermost level
		if (!signs[0] && std::find(signs.begin(), signs.end(), true) != signs.end())
			return refuse("a packed array of signed elements");
		return VerificPortWriter::join({"logic", signs[0] ? "signed" : "", packed + own});
	}

	Json write(const TypeRange *tr)
	{
		VerificPortWriter::SystemVerilog system_verilog;
		std::string unpacked;
		std::string packed = type(tr, unpacked);
		if (!why.empty())
			return Json::object{{"why", why}};
		return Json::object{{"type", packed}, {"unpacked", unpacked}};
	}
};
#endif

const char *get_message_type(msg_type_t msg_type)
{
	switch (msg_type) {
	case VERIFIC_NONE:
		return "VERIFIC-NONE";
	case VERIFIC_ERROR:
		return "VERIFIC-ERROR";
	case VERIFIC_WARNING:
		return "VERIFIC-WARNING";
	case VERIFIC_IGNORE:
		return "VERIFIC-IGNORE";
	case VERIFIC_INFO:
		return "VERIFIC-INFO";
	case VERIFIC_COMMENT:
		return "VERIFIC-COMMENT";
	case VERIFIC_PROGRAM_ERROR:
		return "VERIFIC-PROGRAM_ERROR";
	default:
		return "VERIFIC-UNKNOWN";
	}
}

void msg_func(msg_type_t msg_type, const char *message_id, linefile_type linefile, const char *msg, va_list args)
{
	std::string id = message_id ? stringf("[%s] ",message_id) : "";
	string body = vstringf(msg, args);
	string message = stringf("%s%s\n", id, body);
	auto src = !linefile ? LogSourceLocation{} : LogSourceLocation{LineFile::GetFileName(linefile),
#ifdef VERIFIC_LINEFILE_INCLUDES_COLUMNS
		int(linefile->GetLeftLine()), int(linefile->GetLeftCol()), int(linefile->GetRightLine()), int(linefile->GetRightCol())};
#else
		int(LineFile::GetLineNo(linefile))};
#endif

	// SILIMATE: keep the "VERIFIC-WARNING [VERI-2580] file:line: msg" line and its routing
	// (errors logged as warnings, on stdout) that the downstream logger parses, and report the
	// first error itself rather than "Design elaboration failed; see full log for details"
	string located = linefile ? stringf("%s:%d: ", LineFile::GetFileName(linefile), LineFile::GetLineNo(linefile)) : "";
	located += body;

	if (log_verific_callback) {
		log_verific_callback(int(msg_type), message_id, src, message.c_str());
	} else {
		string message_prefix = stringf("%s [%s] ", get_message_type(msg_type), message_id ? message_id : "");
		if (msg_type == VERIFIC_ERROR || msg_type == VERIFIC_WARNING || msg_type == VERIFIC_PROGRAM_ERROR)
			log_warning_noprefix("%s%s\n", message_prefix, located);
		else
			log("%s%s\n", message_prefix, located);
	}
	if (verific_error_msg.empty() && (msg_type == VERIFIC_ERROR || msg_type == VERIFIC_PROGRAM_ERROR))
		verific_error_msg = located;
}

void set_verific_logging(void (*cb)(int msg_type, const char *message_id, LogSourceLocation src, const char *msg))
{
	Message::SetConsoleOutput(0);
	Message::RegisterCallBackMsg(msg_func);
	log_verific_callback = cb;
}

string get_full_netlist_name(Netlist *nl)
{
	if (nl->NumOfRefs() == 1) {
		Instance *inst = (Instance*)nl->GetReferences()->GetLast();
		return get_full_netlist_name(inst->Owner()) + "." + inst->Name();
	}

	return nl->CellBaseName();
}

std::string format_src_location(DesignObj *obj)
{
	if (obj == nullptr || !obj->Linefile())
		return std::string();
#ifdef VERIFIC_LINEFILE_INCLUDES_COLUMNS
	return stringf("%s:%d.%d-%d.%d", LineFile::GetFileName(obj->Linefile()), obj->Linefile()->GetLeftLine(), obj->Linefile()->GetLeftCol(), obj->Linefile()->GetRightLine(), obj->Linefile()->GetRightCol());
#else
	return stringf("%s:%d", LineFile::GetFileName(obj->Linefile()), LineFile::GetLineNo(obj->Linefile()));
#endif
}

std::string announce_src_location(DesignObj *obj)
{
	std::string loc = format_src_location(obj);
	if (loc.empty())
		return std::string();
	return loc + ": ";
}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
class YosysStreamCallBackHandler : public VerificStreamCallBackHandler
{
public:
	YosysStreamCallBackHandler() : VerificStreamCallBackHandler() { }
	virtual ~YosysStreamCallBackHandler() { }

	virtual verific_stream *GetSysCallStream(const char *file_path)
	{
		if (!file_path) return nullptr;

		linefile_type src_loc = GetFromLocation();

		char *this_file_name = nullptr;
		if (src_loc && !FileSystem::IsAbsolutePath(file_path)) {
			const char *src_file_name = LineFile::GetFileName(src_loc);
			char *dir_name = FileSystem::DirectoryPath(src_file_name);
			if (dir_name) {
				this_file_name = Strings::save(dir_name, "/", file_path);
				Strings::free(dir_name);
				file_path = this_file_name;
			}
		}
		verific_stream *strm = new verific_ifstream(file_path);
		Strings::free(this_file_name);
		return strm;
	}
};

YosysStreamCallBackHandler verific_read_cb;
#endif

// ==================================================================

VerificImporter::VerificImporter(bool mode_gates, bool mode_keep, bool mode_nosva, bool mode_sva_continue, bool mode_names, bool mode_verific, bool mode_autocover, bool mode_fullinit) :
		mode_gates(mode_gates), mode_keep(mode_keep), mode_nosva(mode_nosva), mode_sva_continue(mode_sva_continue),
		mode_names(mode_names), mode_verific(mode_verific), mode_autocover(mode_autocover),
		mode_fullinit(mode_fullinit)
{
}

RTLIL::SigBit VerificImporter::net_map_at(Net *net)
{
	if (net->IsExternalTo(netlist))
		log_error("Found external reference to '%s.%s' in netlist '%s', please use -flatten or -extnets.\n",
				get_full_netlist_name(net->Owner()).c_str(), net->Name(), get_full_netlist_name(netlist).c_str());

	return net_map.at(net);
}

bool is_blackbox(Netlist *nl)
{
	if (nl->IsBlackBox())
		return true;

	// Interface bindings look like parameters, so force a blackbox
	const char *base = nl->CellBaseName();
	if (base && verific_compile_as_blackbox.count(base))
		return true;

	// Empty parameterized RTL must uniquify
	if (nl->HasParameters())
		return false;

	if (nl->IsEmptyBox())
		return true;

	const char *attr = nl->GetAttValue("blackbox");
	if (attr != nullptr && strcmp(attr, "0"))
		return true;

	return false;
}

RTLIL::IdString VerificImporter::new_verific_id(Verific::DesignObj *obj)
{
	RTLIL::IdString base = RTLIL::escape_id(obj->Name());
	int &idx = uniquify_cache[base];
	return module->uniquify(base, idx);
}

RTLIL::IdString VerificImporter::new_verific_id_suffix(RTLIL::IdString id, const char *suffix)
{
	RTLIL::IdString base = stringf("%s_%s", id, suffix);
	int &idx = uniquify_cache[base];
	return module->uniquify(base, idx);
}

static const RTLIL::Const extract_vhdl_boolean(std::string &val)
{
	if (val == "false")
		return RTLIL::Const::from_string("0");
	if (val == "true")
		return RTLIL::Const::from_string("1");
	log_error("Expecting VHDL boolean value.\n");
}

static const RTLIL::Const extract_vhdl_bit(std::string &val, std::string &typ)
{
	if (val.size()==3 && val[0]=='\'' && val.back()=='\'')
		return  RTLIL::Const::from_string(val.substr(1,val.size()-2));
	log_error("Error parsing VHDL %s.\n", typ);
}

static const RTLIL::Const extract_vhdl_bit_vector(std::string &val, std::string &typ)
{
	if (val.size()>1 && val[0]=='\"' && val.back()=='\"') {
		RTLIL::Const c = RTLIL::Const::from_string(val.substr(1,val.size()-2));
		if (typ == "signed")
			c.flags |= RTLIL::CONST_FLAG_SIGNED;
		return c;
	}
	log_error("Error parsing VHDL %s.\n", typ);
}

static const RTLIL::Const extract_vhdl_integer(std::string &val)
{
	char *end;
	return RTLIL::Const((int)std::strtol(val.c_str(), &end, 10));
}

static const RTLIL::Const extract_vhdl_char(std::string &val)
{
	if (val.size()==3 && val[0]=='\"' && val.back()=='\"')
		return RTLIL::Const((int)val[1]);
	log_error("Error parsing VHDL character.\n");
}

static const RTLIL::Const extract_real_value(std::string &val)
{
	RTLIL::Const c(val);
	c.flags |= RTLIL::CONST_FLAG_REAL;
	return c;
}

static const RTLIL::Const extract_vhdl_string(std::string &val)
{
	if (!(val.size()>1 && val[0]=='\"' && val.back()=='\"'))
		log_error("Error parsing VHDL string.\n");
	return RTLIL::Const(val.substr(1,val.size()-2));
}

static const  RTLIL::Const extract_vhdl_const(const char *value, bool output_signed)
{
	RTLIL::Const c;
	char *end;
	int decimal;
	bool is_signed = false;
	std::string val = std::string(value);

	if (val.size()>1 && val[0]=='\"' && val.back()=='\"') {
		std::string data = val.substr(1,val.size()-2);
		bool isBinary = std::all_of(data.begin(), data.end(), [](char c) {return c=='1' || c=='0'; });
		if (isBinary)
			c = RTLIL::Const::from_string(data);
		else
			c = RTLIL::Const(data);
	} else if (val.size()==3 && val[0]=='\'' && val.back()=='\'') {
		c = RTLIL::Const::from_string(val.substr(1,val.size()-2));
	} else if ((value[0] == '-' || (value[0] >= '0' && value[0] <= '9')) &&
			((decimal = std::strtol(value, &end, 10)), !end[0])) {
		is_signed = output_signed;
		c = RTLIL::Const((int)decimal);
	} else if (val == "false") {
		c = RTLIL::Const::from_string("0");
	} else if (val == "true") {
		c = RTLIL::Const::from_string("1");
	} else {
		c = RTLIL::Const(val);
		log_warning("encoding value '%s' as string.\n", value);
	}
	if (is_signed)
		c.flags |= RTLIL::CONST_FLAG_SIGNED;
	return c;
}

static const  RTLIL::Const extract_verilog_const(const char *value, bool allow_string, bool output_signed)
{
	RTLIL::Const c;
	char *end;
	int decimal;
	bool is_signed = false;
	size_t found;
	std::string val = std::string(value);

	if (allow_string && val.size()>1 && val[0]=='\"' && val.back()=='\"') {
		c = RTLIL::Const(val.substr(1,val.size()-2));
	} else if ((found = val.find("'sb")) != std::string::npos) {
		is_signed = output_signed;
		c = RTLIL::Const::from_string(val.substr(found + 3));
	} else if ((found = val.find("'b")) != std::string::npos) {
		c = RTLIL::Const::from_string(val.substr(found + 2));
	} else if ((value[0] == '-' || (value[0] >= '0' && value[0] <= '9')) &&
			((decimal = std::strtol(value, &end, 10)), !end[0])) {
		is_signed = output_signed;
		c = RTLIL::Const((int)decimal);
	} else if (allow_string) {
		c = RTLIL::Const(val);
	} else {
		c = RTLIL::Const(val);
		log_warning("encoding value '%s' as string.\n", value);
	}
	if (is_signed)
		c.flags |= RTLIL::CONST_FLAG_SIGNED;
	return c;
}

// When used as attributes or parameter values Verific constants come already processed.
// - Real string values are already under quotes
// - Numeric values with specified width are always converted to binary
// - Rest of user defined values are handled as 32bit integers
// - There could be some internal values that are strings without quotes
//   so we check if value is all digits or not
//
// Note: For signed values, verific uses <len>'sb<bits> and decimal values can
// also be negative.
static const RTLIL::Const verific_const(const char* type_name, const char *value, DesignObj *obj, bool allow_string = true, bool output_signed = false)
{
	std::string val = std::string(value);
	// VHDL
	if (obj->IsFromVhdl()) {
		if (type_name) {
			std::string typ = std::string(type_name);
			transform(typ.begin(), typ.end(), typ.begin(), ::tolower);
			if (typ ==  "integer" ||  typ == "natural" || typ=="positive") return extract_vhdl_integer(val);
			else if (typ =="boolean") return extract_vhdl_boolean(val);
			else if (typ == "bit" || typ =="std_logic" || typ == "std_ulogic") return extract_vhdl_bit(val,typ);
			else if (typ == "character") return extract_vhdl_char(val);
			else if (typ == "bit_vector" || typ == "std_logic_vector" || typ == "std_ulogic_vector" ||
					 typ == "unsigned" || typ == "signed") return extract_vhdl_bit_vector(val,typ);
			else if (typ == "real") return extract_real_value(val);
			else if (typ == "string") return extract_vhdl_string(val);
			else {
				if (val.size()>1 && val[0]=='\"' && val.back()=='\"')
					return RTLIL::Const(val.substr(1,val.size()-2));
				else if (val.size()==3 && val[0]=='\'' && val.back()=='\'')
					return RTLIL::Const(val.substr(1,val.size()-2));
				else
					return RTLIL::Const(val);
			}
		} else extract_vhdl_const(value, output_signed);
	}
	// SystemVerilog
	if (type_name && strcmp(type_name, "real")==0) {
		return extract_real_value(val);
	} else
		return extract_verilog_const(value, allow_string, output_signed);
}

// SILIMATE: an unknown module's ordered parameters have no name, so number them $1, $2, ... as
// read_verilog does
static RTLIL::IdString verific_param_id(const char *name, int &ordered)
{
	return name ? RTLIL::escape_id(name) : RTLIL::IdString(stringf("$%d", ++ordered));
}

#ifdef YOSYSHQ_VERIFIC_API_VERSION
static const std::string verific_unescape(const char *value)
{
	std::string val = std::string(value);
	if (val.size()>1 && val[0]=='\"' && val.back()=='\"')
		return val.substr(1,val.size()-2);
	return value;
}
#endif

void VerificImporter::import_attributes(dict<RTLIL::IdString, RTLIL::Const> &attributes, DesignObj *obj, Netlist *nl, int wire_width_hint)
{
	if (!obj)
		return;

	MapIter mi;
	Att *attr;

	if (obj->Linefile())
		attributes[ID::src] = format_src_location(obj);

	FOREACH_ATTRIBUTE(obj, mi, attr) {
		if (!strcmp(attr->Key(), " interface_port")) {
			attributes[ID(interface_port)] = RTLIL::Const(1);
			continue;
		}
		if (attr->Key()[0] == ' ' || attr->Value() == nullptr)
			continue;
		attributes[RTLIL::escape_id(attr->Key())] = verific_const(nullptr, attr->Value(), obj);
	}

	if (nl) {
		auto type_range = nl->GetTypeRange(obj->Name());
		if (!type_range)
			return;
		if (nl->IsFromVhdl() && type_range->IsTypeScalar()) {
			const long long bottom_bound = type_range->GetScalarRangeLeftBound();
			const long long top_bound = type_range->GetScalarRangeRightBound();
			int bit_width = type_range->LeftRangeBound()+1;
			if (bit_width <= 0) { // VHDL null range
				if (wire_width_hint >= 0)
					bit_width = wire_width_hint;
				else
					bit_width = 64; //fallback, currently largest integer width that verific will allow (in vhdl2019 mode)
			} else {
				if (wire_width_hint >= 0) log_assert(bit_width == wire_width_hint);
			}
			RTLIL::Const bottom_const(bottom_bound, bit_width);
			RTLIL::Const top_const(top_bound, bit_width);
			if (bottom_bound < 0 || top_bound < 0) {
				bottom_const.flags |= RTLIL::CONST_FLAG_SIGNED;
				top_const.flags |= RTLIL::CONST_FLAG_SIGNED;
			}
			attributes.emplace(ID(bottom_bound), bottom_const);
			attributes.emplace(ID(top_bound), top_const);
		}
		if (!type_range->IsTypeEnum())
			return;
#ifdef VERIFIC_VHDL_SUPPORT
		if (nl->IsFromVhdl() && strcmp(type_range->GetTypeName(), "STD_LOGIC") == 0)
			return;
#endif
		auto type_name = type_range->GetTypeName();
		if (!type_name)
			return;
		attributes.emplace(ID::wiretype, RTLIL::escape_id(type_name));

		MapIter mi;
		const char *k, *v;
		FOREACH_MAP_ITEM(type_range->GetEnumIdMap(), mi, &k, &v) {
			if (nl->IsFromVerilog()) {
				auto const value = verific_const(type_name, v, nl, false);

				attributes.emplace(stringf("\\enum_value_%s", value.as_string()), RTLIL::escape_id(k));
			}
#ifdef VERIFIC_VHDL_SUPPORT
			else if (nl->IsFromVhdl()) {
				// Expect "<binary>" or plain <binary>
				auto p = v;
				if (p) {
					if (*p != '"') {
						auto l = strlen(p);
						auto q = (char*)malloc(l+1);
						strncpy(q, p, l);
						q[l] = '\0';
						for(char *ptr = q; *ptr; ++ptr )*ptr = tolower(*ptr);
						attributes.emplace(stringf("\\enum_value_%s", q), RTLIL::escape_id(k));
					} else {
						auto *q = p+1;
						for (; *q != '"'; q++)
							if (*q != '0' && *q != '1') {
								p = nullptr;
								break;
							}
						if (p && *(q+1) != '\0')
							p = nullptr;

						if (p != nullptr)
						{
							auto l = strlen(p);
							auto q = (char*)malloc(l+1-2);
							strncpy(q, p+1, l-2);
							q[l-2] = '\0';
							attributes.emplace(stringf("\\enum_value_%s", q), RTLIL::escape_id(k));
							free(q);
						}
					}
				}
				if (p == nullptr)
					log_error("%sExpected TypeRange value '%s' to be of form \"<binary>\" or <binary>.\n", announce_src_location(obj), v);
			}
#endif
		}
	}
}

RTLIL::SigBit VerificImporter::netToSigBit(Verific::Net *net) {
	if (net && net->IsGnd())
		return RTLIL::State::S0;
	else if (net && net->IsPwr())
		return RTLIL::State::S1;
	else if (net && net->IsX())
		return RTLIL::State::Sx;
	else if (net)
		return net_map_at(net);
	else
		return RTLIL::State::Sz;
}

RTLIL::SigSpec VerificImporter::operatorInput(Instance *inst)
{
	RTLIL::SigSpec sig;
	for (int i = int(inst->InputSize())-1; i >= 0; i--) {
		Net *net = inst->GetInputBit(i);
		sig.append(netToSigBit(net));
	}
	return sig;
}

RTLIL::SigSpec VerificImporter::operatorInput1(Instance *inst)
{
	RTLIL::SigSpec sig;
	for (int i = int(inst->Input1Size())-1; i >= 0; i--) {
		Net *net = inst->GetInput1Bit(i);
		sig.append(netToSigBit(net));
	}
	return sig;
}

RTLIL::SigSpec VerificImporter::operatorInput2(Instance *inst)
{
	RTLIL::SigSpec sig;
	for (int i = int(inst->Input2Size())-1; i >= 0; i--) {
		Net *net = inst->GetInput2Bit(i);
		sig.append(netToSigBit(net));
	}
	return sig;
}

RTLIL::SigSpec VerificImporter::operatorInport(Instance *inst, const char *portname)
{
	PortBus *portbus = inst->View()->GetPortBus(portname);
	if (portbus) {
		RTLIL::SigSpec sig;
		for (unsigned i = 0; i < portbus->Size(); i++) {
			Net *net = inst->GetNet(portbus->ElementAtIndex(i));
			if (net) {
				if (net->IsConstant()) {
					if (net->IsGnd())
						sig.append(RTLIL::State::S0);
					else if (net->IsPwr())
						sig.append(RTLIL::State::S1);
					else if (net->IsX())
						sig.append(RTLIL::State::Sx);
					else
						sig.append(RTLIL::State::Sz);
				}
				else
					sig.append(net_map_at(net));
			} else
				sig.append(RTLIL::State::Sz);
		}
		return sig;
	} else {
		Port *port = inst->View()->GetPort(portname);
		log_assert(port != NULL);
		Net *net = inst->GetNet(port);
		return net_map_at(net);
	}
}

RTLIL::SigSpec VerificImporter::operatorInportCase(Instance *inst, const char *portname)
{
	PortBus *portbus = inst->View()->GetPortBus(portname);
	if (portbus) {
		RTLIL::SigSpec sig;
		for (unsigned i = 0; i < portbus->Size(); i++) {
			Net *net = inst->GetNet(portbus->ElementAtIndex(i));
			if (net) {
				if (net->IsConstant()) {
					if (net->IsGnd())
						sig.append(RTLIL::State::S0);
					else if (net->IsPwr())
						sig.append(RTLIL::State::S1);
					else
						sig.append(RTLIL::State::Sa);
				}
				else
					sig.append(net_map_at(net));
			} else
				sig.append(RTLIL::State::Sa);
		}
		return sig;
	} else {
		Port *port = inst->View()->GetPort(portname);
		log_assert(port != NULL);
		Net *net = inst->GetNet(port);
		return net_map_at(net);
	}
}

RTLIL::SigSpec VerificImporter::operatorOutput(Instance *inst, const pool<Net*> *any_all_nets)
{
	RTLIL::SigSpec sig;
	RTLIL::Wire *dummy_wire = NULL;
	for (int i = int(inst->OutputSize())-1; i >= 0; i--)
		if (inst->GetOutputBit(i) && (!any_all_nets || !any_all_nets->count(inst->GetOutputBit(i)))) {
			sig.append(net_map_at(inst->GetOutputBit(i)));
			dummy_wire = NULL;
		} else {
			if (dummy_wire == NULL)
				dummy_wire = module->addWire(new_verific_id_suffix(RTLIL::escape_id(inst->Name()), "out"));
			else
				dummy_wire->width++;
			sig.append(RTLIL::SigSpec(dummy_wire, dummy_wire->width - 1));
		}
	return sig;
}

bool VerificImporter::import_netlist_instance_gates(Instance *inst, RTLIL::IdString inst_name)
{
	if (inst->Type() == PRIM_AND) {
		module->addAndGate(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_NAND) {
		RTLIL::SigSpec tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"));
		module->addAndGate(new_verific_id(inst), net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), tmp);
		module->addNotGate(inst_name, tmp, net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_OR) {
		module->addOrGate(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_NOR) {
		RTLIL::SigSpec tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"));
		module->addOrGate(new_verific_id(inst), net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), tmp);
		module->addNotGate(inst_name, tmp, net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_XOR) {
		module->addXorGate(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_XNOR) {
		module->addXnorGate(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_BUF) {
		auto outnet = inst->GetOutput();
		if (!any_all_nets.count(outnet))
			module->addBufGate(inst_name, net_map_at(inst->GetInput()), net_map_at(outnet));
		return true;
	}

	if (inst->Type() == PRIM_INV) {
		module->addNotGate(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_PULLUP) {
		module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S1);
		return true;
	}

	if (inst->Type() == PRIM_PULLDOWN) {
		module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S0);
		return true;
	}

	if (inst->Type() == PRIM_MUX) {
		module->addMuxGate(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetControl()), net_map_at(inst->GetOutput()));
		return true;
	}

	if ((inst->Type() == PRIM_TRI) || (inst->Type() == PRIM_BUFIF1)) {
		module->addMuxGate(inst_name, RTLIL::State::Sz, net_map_at(inst->GetInput()), net_map_at(inst->GetControl()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_FADD)
	{
		RTLIL::SigSpec a = net_map_at(inst->GetInput1()), b = net_map_at(inst->GetInput2()), c = net_map_at(inst->GetCin());
		RTLIL::SigSpec x = inst->GetCout() ? net_map_at(inst->GetCout()) : module->addWire(new_verific_id_suffix(inst_name, "x"));
		RTLIL::SigSpec y = inst->GetOutput() ? net_map_at(inst->GetOutput()) : module->addWire(new_verific_id_suffix(inst_name, "y"));
		RTLIL::SigSpec tmp1 = module->addWire(new_verific_id_suffix(inst_name, "tmp1"));
		RTLIL::SigSpec tmp2 = module->addWire(new_verific_id_suffix(inst_name, "tmp2"));
		RTLIL::SigSpec tmp3 = module->addWire(new_verific_id_suffix(inst_name, "tmp3"));
		module->addXorGate(new_verific_id_suffix(inst_name, "tmp1_xor"), a, b, tmp1);
		module->addXorGate(inst_name, tmp1, c, y);
		module->addAndGate(new_verific_id_suffix(inst_name, "tmp2_and"), tmp1, c, tmp2);
		module->addAndGate(new_verific_id_suffix(inst_name, "tmp3_and"), a, b, tmp3);
		module->addOrGate(new_verific_id_suffix(inst_name, "x_or"), tmp2, tmp3, x);
		return true;
	}

	if (inst->Type() == PRIM_DFFRS)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		if (inst->GetSet()->IsGnd() && inst->GetReset()->IsGnd())
			clocking.addDff(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else if (inst->GetSet()->IsGnd())
			clocking.addAdff(inst_name, net_map_at(inst->GetReset()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()), State::S0);
		else if (inst->GetReset()->IsGnd())
			clocking.addAdff(inst_name, net_map_at(inst->GetSet()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()), State::S1);
		else
			clocking.addDffsr(inst_name, net_map_at(inst->GetSet()), net_map_at(inst->GetReset()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_DLATCHRS)
	{
		if (inst->GetSet()->IsGnd() && inst->GetReset()->IsGnd())
			module->addDlatch(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else
			module->addDlatchsr(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetSet()), net_map_at(inst->GetReset()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_DFF)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		if (inst->GetAsyncCond()->IsGnd())
			clocking.addDff(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else
			clocking.addAldff(inst_name, net_map_at(inst->GetAsyncCond()), net_map_at(inst->GetAsyncVal()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		return true;
	}

	if (inst->Type() == PRIM_DLATCH)
	{
		if (inst->GetAsyncCond()->IsGnd()) {
			module->addDlatch(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		} else {
			RTLIL::SigSpec sig_set = module->And(new_verific_id_suffix(inst_name, "set"), net_map_at(inst->GetAsyncCond()), net_map_at(inst->GetAsyncVal()));
			RTLIL::SigSpec sig_adata_inv = module->Not(new_verific_id_suffix(inst_name, "adata_inv"), net_map_at(inst->GetAsyncVal()));
			RTLIL::SigSpec sig_clr = module->And(new_verific_id_suffix(inst_name, "clr"), net_map_at(inst->GetAsyncCond()), sig_adata_inv);
			module->addDlatchsr(inst_name, net_map_at(inst->GetControl()), sig_set, sig_clr, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		}
		return true;
	}

	return false;
}

bool VerificImporter::import_netlist_instance_cells(Instance *inst, RTLIL::IdString inst_name)
{
	RTLIL::Cell *cell = nullptr;

	if (inst->Type() == PRIM_AND) {
		cell = module->addAnd(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_NAND) {
		RTLIL::SigSpec tmp = module->addWire(new_verific_id_suffix(inst_name, "and"));
		cell = module->addAnd(new_verific_id_suffix(inst_name, "and"), net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), tmp);
		import_attributes(cell->attributes, inst);
		cell = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_OR) {
		cell = module->addOr(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_NOR) {
		RTLIL::SigSpec tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"));
		cell = module->addOr(new_verific_id_suffix(inst_name, "or"), net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), tmp);
		import_attributes(cell->attributes, inst);
		cell = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_XOR) {
		cell = module->addXor(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_XNOR) {
		cell = module->addXnor(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_INV) {
		cell = module->addNot(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_PULLUP) {
		module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S1);
		return true;
	}

	if (inst->Type() == PRIM_PULLDOWN) {
		module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S0);
		return true;
	}

	if (inst->Type() == PRIM_MUX) {
		cell = module->addMux(inst_name, net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), net_map_at(inst->GetControl()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if ((inst->Type() == PRIM_TRI) || (inst->Type() == PRIM_BUFIF1)) {
		cell = module->addMux(inst_name, RTLIL::State::Sz, net_map_at(inst->GetInput()), net_map_at(inst->GetControl()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_FADD)
	{
		RTLIL::SigSpec a_plus_b = module->addWire(new_verific_id_suffix(inst_name, "a_plus_b"), 2);
		RTLIL::SigSpec y = inst->GetOutput() ? net_map_at(inst->GetOutput()) : module->addWire(new_verific_id_suffix(inst_name, "y"));
		if (inst->GetCout())
			y.append(net_map_at(inst->GetCout()));
		cell = module->addAdd(new_verific_id(inst), net_map_at(inst->GetInput1()), net_map_at(inst->GetInput2()), a_plus_b);
		import_attributes(cell->attributes, inst);
		cell = module->addAdd(inst_name, a_plus_b, net_map_at(inst->GetCin()), y);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == PRIM_DFFRS)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		if (inst->GetSet()->IsGnd() && inst->GetReset()->IsGnd())
			cell = clocking.addDff(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else if (inst->GetSet()->IsGnd())
			cell = clocking.addAdff(inst_name, net_map_at(inst->GetReset()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()), RTLIL::State::S0);
		else if (inst->GetReset()->IsGnd())
			cell = clocking.addAdff(inst_name, net_map_at(inst->GetSet()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()), RTLIL::State::S1);
		else
			cell = clocking.addDffsr(inst_name, net_map_at(inst->GetSet()), net_map_at(inst->GetReset()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE
		return true;
	}

	if (inst->Type() == PRIM_DLATCHRS)
	{
		if (inst->GetSet()->IsGnd() && inst->GetReset()->IsGnd())
			cell = module->addDlatch(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else
			cell = module->addDlatchsr(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetSet()), net_map_at(inst->GetReset()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE
		return true;
	}

	if (inst->Type() == PRIM_DFF)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		if (inst->GetAsyncCond()->IsGnd())
			cell = clocking.addDff(inst_name, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		else
			cell = clocking.addAldff(inst_name, net_map_at(inst->GetAsyncCond()), net_map_at(inst->GetAsyncVal()),
					net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE
		return true;
	}

	if (inst->Type() == PRIM_DLATCH)
	{
		if (inst->GetAsyncCond()->IsGnd()) {
			cell = module->addDlatch(inst_name, net_map_at(inst->GetControl()), net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		} else {
			RTLIL::SigSpec sig_set = module->And(new_verific_id_suffix(inst_name, "set"), net_map_at(inst->GetAsyncCond()), net_map_at(inst->GetAsyncVal()));
			RTLIL::SigSpec sig_adata_inv = module->Not(new_verific_id_suffix(inst_name, "adata_inv"), net_map_at(inst->GetAsyncVal()));
			RTLIL::SigSpec sig_clr = module->And(new_verific_id_suffix(inst_name, "clr"), net_map_at(inst->GetAsyncCond()), sig_adata_inv);
			cell = module->addDlatchsr(inst_name, net_map_at(inst->GetControl()), sig_set, sig_clr, net_map_at(inst->GetInput()), net_map_at(inst->GetOutput()));
		}
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE
		return true;
	}

	#define IN  operatorInput(inst)
	#define IN1 operatorInput1(inst)
	#define IN2 operatorInput2(inst)
	#define OUT operatorOutput(inst)
	#define FILTERED_OUT operatorOutput(inst, &any_all_nets)
	#define SIGNED inst->View()->IsSigned()

	if (inst->Type() == OPER_ADDER) {
		RTLIL::SigSpec out = OUT;
		if (inst->GetCout() != NULL)
			out.append(net_map_at(inst->GetCout()));
		if (inst->GetCin()->IsGnd()) {
			cell = module->addAdd(inst_name, IN1, IN2, out, SIGNED);
			import_attributes(cell->attributes, inst);
		} else {
			RTLIL::SigSpec tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"), GetSize(out));
			cell = module->addAdd(new_verific_id_suffix(inst_name, "cin"), IN1, IN2, tmp, SIGNED);
			import_attributes(cell->attributes, inst);
			cell = module->addAdd(inst_name, tmp, net_map_at(inst->GetCin()), out, false);
			import_attributes(cell->attributes, inst);
		}
		return true;
	}

	if (inst->Type() == OPER_MULTIPLIER) {
		cell = module->addMul(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_DIVIDER) {
		cell = module->addDiv(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_MODULO) {
		cell = module->addMod(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REMAINDER) {
		cell = module->addMod(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_SHIFT_LEFT) {
		cell = module->addShl(inst_name, IN1, IN2, OUT, false);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_ENABLED_DECODER) {
		RTLIL::SigSpec vec;
		vec.append(net_map_at(inst->GetControl()));
		for (unsigned i = 1; i < inst->OutputSize(); i++) {
			vec.append(RTLIL::State::S0);
		}
		cell = module->addShl(inst_name, vec, IN, OUT, false);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_DECODER) {
		RTLIL::SigSpec vec;
		vec.append(RTLIL::State::S1);
		for (unsigned i = 1; i < inst->OutputSize(); i++) {
			vec.append(RTLIL::State::S0);
		}
		cell = module->addShl(inst_name, vec, IN, OUT, false);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_SHIFT_RIGHT) {
		Net *net_cin = inst->GetCin();
		Net *net_a_msb = inst->GetInput1Bit(0);
		if (net_cin->IsGnd())
			cell = module->addShr(inst_name, IN1, IN2, OUT, false);
		else if (net_cin == net_a_msb)
			cell = module->addSshr(inst_name, IN1, IN2, OUT, true);
		else {
			// SILIMATE: carry_in fills the vacated bits, so shift {carry_in, A} arithmetically.
			// It need not be a constant net: a constant that also reaches a port of an unknown
			// (black-boxed) module has that port as its first driver, and IsGnd() fails.
			RTLIL::SigSpec a = IN1;
			a.append(netToSigBit(net_cin));
			cell = module->addSshr(inst_name, a, IN2, OUT, true);
		}
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_AND) {
		cell = module->addReduceAnd(inst_name, IN, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_NAND) {
		Wire *tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"));
		cell = module->addReduceAnd(new_verific_id_suffix(inst_name, "reduce_and"), IN, tmp, SIGNED);
		Cell *inv = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		import_attributes(inv->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_OR) {
		cell = module->addReduceOr(inst_name, IN, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_XOR) {
		cell = module->addReduceXor(inst_name, IN, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_XNOR) {
		cell = module->addReduceXnor(inst_name, IN, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_REDUCE_NOR) {
		Wire *tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"));
		cell = module->addReduceOr(new_verific_id_suffix(inst_name, "reduce_or"), IN, tmp, SIGNED);
		Cell *inv = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		import_attributes(inv->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_LESSTHAN) {
		Net *net_cin = inst->GetCin();
		if (net_cin->IsGnd())
			cell = module->addLt(inst_name, IN1, IN2, net_map_at(inst->GetOutput()), SIGNED);
		else if (net_cin->IsPwr())
			cell = module->addLe(inst_name, IN1, IN2, net_map_at(inst->GetOutput()), SIGNED);
		else {
			// SILIMATE: carry_in selects a <= b over a < b. It need not be a constant net; see
			// OPER_SHIFT_RIGHT.
			RTLIL::SigSpec lt = module->addWire(new_verific_id_suffix(inst_name, "lt"));
			RTLIL::SigSpec le = module->addWire(new_verific_id_suffix(inst_name, "le"));
			import_attributes(module->addLt(new_verific_id_suffix(inst_name, "lt"), IN1, IN2, lt, SIGNED)->attributes, inst);
			import_attributes(module->addLe(new_verific_id_suffix(inst_name, "le"), IN1, IN2, le, SIGNED)->attributes, inst);
			cell = module->addMux(inst_name, lt, le, netToSigBit(net_cin), net_map_at(inst->GetOutput()));
		}
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_AND) {
		cell = module->addAnd(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_OR) {
		cell = module->addOr(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_XOR) {
		cell = module->addXor(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_XNOR) {
		cell = module->addXnor(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_NAND) {
		// RTLIL has no word-level $nand cell, so emit $and + $not,
		// mirroring how OPER_REDUCE_NOR is decomposed above.
		RTLIL::SigSpec out = OUT;
		Wire *tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"), GetSize(out));
		cell = module->addAnd(new_verific_id_suffix(inst_name, "and"), IN1, IN2, tmp, SIGNED);
		Cell *inv = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, out);
		import_attributes(cell->attributes, inst);
		import_attributes(inv->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_NOR) {
		// RTLIL has no word-level $nor cell, so emit $or + $not,
		// mirroring how OPER_REDUCE_NOR is decomposed above.
		RTLIL::SigSpec out = OUT;
		Wire *tmp = module->addWire(new_verific_id_suffix(inst_name, "mid"), GetSize(out));
		cell = module->addOr(new_verific_id_suffix(inst_name, "or"), IN1, IN2, tmp, SIGNED);
		Cell *inv = module->addNot(new_verific_id_suffix(inst_name, "inv"), tmp, out);
		import_attributes(cell->attributes, inst);
		import_attributes(inv->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_BUF) {
		cell = module->addPos(inst_name, IN, FILTERED_OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_INV) {
		cell = module->addNot(inst_name, IN, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_MINUS) {
		cell = module->addSub(inst_name, IN1, IN2, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_UMINUS) {
		cell = module->addNeg(inst_name, IN, OUT, SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_EQUAL) {
		cell = module->addEq(inst_name, IN1, IN2, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_NEQUAL) {
		cell = module->addNe(inst_name, IN1, IN2, net_map_at(inst->GetOutput()), SIGNED);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_MUX) {
		cell = module->addMux(inst_name, IN1, IN2, net_map_at(inst->GetControl()), OUT);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_NTO1MUX) {
		cell = module->addBmux(inst_name, IN2, IN1, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_NTO1MUX)
	{
		cell = module->addBmux(inst_name, IN2, IN1, OUT);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_SELECTOR)
	{
		cell = module->addPmux(inst_name, State::S0, IN2, IN1, net_map_at(inst->GetOutput()));
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_SELECTOR)
	{
		SigSpec out = OUT;
		cell = module->addPmux(inst_name, SigSpec(State::S0, GetSize(out)), IN2, IN1, out);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_TRI) {
		cell = module->addMux(inst_name, RTLIL::SigSpec(RTLIL::State::Sz, inst->OutputSize()), IN, net_map_at(inst->GetControl()), OUT);
		import_attributes(cell->attributes, inst);
		return true;
	}

	if (inst->Type() == OPER_WIDE_DFFRS)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		RTLIL::SigSpec sig_set = operatorInport(inst, "set");
		RTLIL::SigSpec sig_reset = operatorInport(inst, "reset");

		if (sig_set.is_fully_const() && !sig_set.as_bool() && sig_reset.is_fully_const() && !sig_reset.as_bool())
			cell = clocking.addDff(inst_name, IN, OUT);
		else
			cell = clocking.addDffsr(inst_name, sig_set, sig_reset, IN, OUT);
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE

		return true;
	}

	if (inst->Type() == OPER_WIDE_DLATCHRS)
	{
		RTLIL::SigSpec sig_set = operatorInport(inst, "set");
		RTLIL::SigSpec sig_reset = operatorInport(inst, "reset");

		if (sig_set.is_fully_const() && !sig_set.as_bool() && sig_reset.is_fully_const() && !sig_reset.as_bool())
			cell = module->addDlatch(inst_name, net_map_at(inst->GetControl()), IN, OUT);
		else
			cell = module->addDlatchsr(inst_name, net_map_at(inst->GetControl()), sig_set, sig_reset, IN, OUT);
		import_attributes(cell->attributes, inst);
		rtl_binder.stamp(inst, cell); // SILIMATE

		return true;
	}

	if (inst->Type() == OPER_WIDE_DFF)
	{
		VerificClocking clocking(this, inst->GetClock());
		log_assert(clocking.disable_sig == State::S0);
		log_assert(clocking.body_net == nullptr);

		RTLIL::SigSpec sig_d = IN;
		RTLIL::SigSpec sig_q = OUT;
		RTLIL::SigSpec sig_adata = IN1;
		RTLIL::SigSpec sig_acond = IN2;

		if (sig_acond.is_fully_const() && !sig_acond.as_bool()) {
			cell = clocking.addDff(inst_name, sig_d, sig_q);
			import_attributes(cell->attributes, inst);
			rtl_binder.stamp(inst, sig_q, {cell}); // SILIMATE
		} else {
			int offset = 0, width = 0;
			std::vector<RTLIL::Cell *> chunks; // SILIMATE
			for (offset = 0; offset < GetSize(sig_acond); offset += width) {
				for (width = 1; offset+width < GetSize(sig_acond); width++)
					if (sig_acond[offset] != sig_acond[offset+width]) break;
				cell = clocking.addAldff(module->uniquify(inst_name), sig_acond[offset], sig_adata.extract(offset, width),
						sig_d.extract(offset, width), sig_q.extract(offset, width));
				import_attributes(cell->attributes, inst);
				chunks.push_back(cell); // SILIMATE
			}
			rtl_binder.stamp(inst, sig_q, chunks); // SILIMATE
		}

		return true;
	}

	if (inst->Type() == OPER_WIDE_DLATCH)
	{
		RTLIL::SigSpec sig_d = IN;
		RTLIL::SigSpec sig_q = OUT;
		RTLIL::SigSpec sig_adata = IN1;
		RTLIL::SigSpec sig_acond = IN2;

		if (sig_acond.is_fully_const() && !sig_acond.as_bool()) {
			cell = module->addDlatch(inst_name, net_map_at(inst->GetControl()), sig_d, sig_q);
			import_attributes(cell->attributes, inst);
			rtl_binder.stamp(inst, sig_q, {cell}); // SILIMATE
		} else {
			int offset = 0, width = 0;
			std::vector<RTLIL::Cell *> chunks; // SILIMATE
			for (offset = 0; offset < GetSize(sig_acond); offset += width) {
				for (width = 1; offset+width < GetSize(sig_acond); width++)
					if (sig_acond[offset] != sig_acond[offset+width]) break;
				RTLIL::SigSpec sig_set = module->Mux(new_verific_id_suffix(inst_name, "set"), RTLIL::SigSpec(0, width), sig_adata.extract(offset, width), sig_acond[offset]);
				RTLIL::SigSpec sig_adata_inv = module->Not(new_verific_id_suffix(inst_name, "adata_inv"), sig_adata.extract(offset, width));
				RTLIL::SigSpec sig_clr = module->Mux(new_verific_id_suffix(inst_name, "clr"), RTLIL::SigSpec(0, width), sig_adata_inv, sig_acond[offset]);
				cell = module->addDlatchsr(module->uniquify(inst_name), net_map_at(inst->GetControl()), sig_set, sig_clr,
						sig_d.extract(offset, width), sig_q.extract(offset, width));
				import_attributes(cell->attributes, inst);
				chunks.push_back(cell); // SILIMATE
			}
			rtl_binder.stamp(inst, sig_q, chunks); // SILIMATE
		}

		return true;
	}

	if (inst->Type() == OPER_WIDE_CASE_SELECT_BOX)
	{
		RTLIL::SigSpec sig_out_val = operatorInport(inst, "out_value");
		RTLIL::SigSpec sig_select = operatorInport(inst, "select");
		RTLIL::SigSpec sig_select_values = operatorInportCase(inst, "select_values");
		RTLIL::SigSpec sig_data_values = operatorInport(inst, "data_values");
		RTLIL::SigSpec sig_data_default = operatorInport(inst, "default_value");

		RTLIL::Process *proc = module->addProcess(new_verific_id(inst));
		import_attributes(proc->attributes, inst);

		RTLIL::CaseRule *current_case = &proc->root_case;
		current_case = &proc->root_case;

		RTLIL::SwitchRule *sw = new RTLIL::SwitchRule;
		sw->signal = sig_select;
		current_case->switches.push_back(sw);

		unsigned select_width = inst->InputSize();
		unsigned data_width = inst->OutputSize();
		unsigned offset_data = 0;
		unsigned offset_select = 0;

		OperWideCaseSelector* selector = (OperWideCaseSelector*) inst->View();

		for (unsigned i = 0 ; i < selector->GetNumBranches() ; ++i) {

			SigSig action(sig_out_val, sig_data_values.extract(offset_data, data_width));
			offset_data += data_width;

			for (unsigned j = 0 ; j < selector->GetNumConditions(i) ; ++j) {
				Array left_bound, right_bound ;
				selector->GetCondition(i, j, &left_bound, &right_bound);

				SigSpec sel_left = sig_select_values.extract(offset_select, select_width);
				offset_select += select_width;

				if (right_bound.Size()) {
					SigSpec sel_right = sig_select_values.extract(offset_select, select_width);
					offset_select += select_width;

					log_assert(sel_right.is_fully_const() && sel_right.is_fully_def());
					log_assert(sel_left.is_fully_const() && sel_right.is_fully_def());

					int32_t left = sel_left.as_int();
					int32_t right = sel_right.as_int();
					int width = sel_left.size();

					for (int32_t i = right; i<left; i++) {
						RTLIL::CaseRule *cs = new RTLIL::CaseRule;
						cs->compare.push_back(RTLIL::Const(i,width));
						cs->actions.push_back(action);
						sw->cases.push_back(cs);
					}
				}

				RTLIL::CaseRule *cs = new RTLIL::CaseRule;
				cs->compare.push_back(sel_left);
				cs->actions.push_back(action);
				sw->cases.push_back(cs);
			}
		}
		RTLIL::CaseRule *cs_default = new RTLIL::CaseRule;
		cs_default->actions.push_back(SigSig(sig_out_val, sig_data_default));
		sw->cases.push_back(cs_default);

		return true;
	}

#ifdef VERIFIC_UPF_SUPPORT
	if (inst->Type() == PRIM_UPF_POWER_SWITCH)
	{
		log("TODO: PRIM_UPF_POWER_SWITCH\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_RETENTION_DLATCH)
	{
		log("TODO: PRIM_UPF_RETENTION_DLATCH\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_RETENTION_DLATCHRS)
	{
		log("TODO: PRIM_UPF_RETENTION_DLATCHRS\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_RETENTION_DFF)
	{
		log("TODO: PRIM_UPF_RETENTION_DFF\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_RETENTION_DFFRS)
	{
		log("TODO: PRIM_UPF_RETENTION_DFFRS\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_ISOLATION)
	{
		log("TODO: PRIM_UPF_ISOLATION\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_LEVEL_SHIFTER)
	{
		log("TODO: PRIM_UPF_LEVEL_SHIFTER\n");
		return true;
	}
	if (inst->Type() == PRIM_UPF_REPEATER)
	{
		log("TODO: PRIM_UPF_REPEATER\n");
		return true;
	}
#endif

#ifdef YOSYSHQ_VERIFIC_API_VERSION
	if (inst->Type() == OPER_YOSYSHQ_SET_TAG)
	{
		RTLIL::SigSpec sig_expr = operatorInport(inst, "expr");
		RTLIL::SigSpec sig_set_mask = operatorInport(inst, "set_mask");
		RTLIL::SigSpec sig_clr_mask = operatorInport(inst, "clr_mask");
		RTLIL::SigSpec sig_o = operatorOutput(inst);
		std::string tag = inst->GetAtt("tag") ? verific_unescape(inst->GetAttValue("tag")) : "";
		module->connect(sig_o, module->SetTag(new_verific_id(inst), tag, sig_expr, sig_set_mask, sig_clr_mask));
		return true;
	}
	if (inst->Type() == OPER_YOSYSHQ_GET_TAG)
	{
		std::string tag = inst->GetAtt("tag") ? verific_unescape(inst->GetAttValue("tag")) : "";
		module->connect(operatorOutput(inst),module->GetTag(new_verific_id(inst), tag, operatorInput(inst)));
		return true;
	}
	if (inst->Type() == OPER_YOSYSHQ_OVERWRITE_TAG)
	{
		RTLIL::SigSpec sig_signal = operatorInport(inst, "signal");
		RTLIL::SigSpec sig_set_mask = operatorInport(inst, "set_mask");
		RTLIL::SigSpec sig_clr_mask = operatorInport(inst, "clr_mask");
		std::string tag = inst->GetAtt("tag") ? verific_unescape(inst->GetAttValue("tag")) : "";
		module->addOverwriteTag(new_verific_id(inst), tag, sig_signal, sig_set_mask, sig_clr_mask);
		return true;
	}
	if (inst->Type() == OPER_YOSYSHQ_ORIGINAL_TAG)
	{
		std::string tag = inst->GetAtt("tag") ? verific_unescape(inst->GetAttValue("tag")) : "";
		module->connect(operatorOutput(inst),module->OriginalTag(new_verific_id(inst), tag, operatorInput(inst)));
		return true;
	}
	if (inst->Type() == OPER_YOSYSHQ_FUTURE_FF)
	{
		module->connect(operatorOutput(inst),module->FutureFF(new_verific_id(inst), operatorInput(inst)));
		return true;
	}
#endif

	#undef IN
	#undef IN1
	#undef IN2
	#undef OUT
	#undef SIGNED

	return false;
}

void VerificImporter::merge_past_ffs_clock(pool<RTLIL::Cell*> &candidates, SigBit clock, bool clock_pol)
{
	bool keep_running = true;
	SigMap sigmap;

	while (keep_running)
	{
		keep_running = false;

		dict<SigBit, pool<RTLIL::Cell*>> dbits_db;
		SigSpec dbits;

		for (auto cell : candidates) {
			SigBit bit = sigmap(cell->getPort(ID::D));
			dbits_db[bit].insert(cell);
			dbits.append(bit);
		}

		dbits.sort_and_unify();

		for (auto chunk : dbits.chunks())
		{
			SigSpec sig_d = chunk;

			if (chunk.wire == nullptr || GetSize(sig_d) == 1)
				continue;

			RTLIL::Cell *cell = *dbits_db.at(sig_d[0]).begin(); // SILIMATE: Improve the naming
			SigSpec sig_q = module->addWire(NEW_ID2_SUFFIX("q"), GetSize(sig_d)); // SILIMATE: Improve the naming
			RTLIL::Cell *new_ff = module->addDff(NEW_ID2, clock, sig_d, sig_q, clock_pol); // SILIMATE: Improve the naming

			if (verific_verbose)
				log("  merging single-bit past_ffs into new %d-bit ff %s.\n", GetSize(sig_d), new_ff);

			for (int i = 0; i < GetSize(sig_d); i++)
				for (auto old_ff : dbits_db[sig_d[i]])
				{
					if (verific_verbose)
						log("    replacing old ff %s on bit %d.\n", old_ff, i);

					SigBit old_q = old_ff->getPort(ID::Q);
					SigBit new_q = sig_q[i];

					sigmap.add(old_q, new_q);
					module->connect(old_q, new_q);
					candidates.erase(old_ff);
					module->remove(old_ff);
					keep_running = true;
				}
		}
	}
}

void VerificImporter::merge_past_ffs(pool<RTLIL::Cell*> &candidates)
{
	dict<pair<SigBit, int>, pool<RTLIL::Cell*>> database;

	for (auto cell : candidates)
	{
		if (cell->type != ID($dff)) continue;
		SigBit clock = cell->getPort(ID::CLK);
		bool clock_pol = cell->getParam(ID::CLK_POLARITY).as_bool();
		database[make_pair(clock, int(clock_pol))].insert(cell);
	}

	for (auto it : database)
		merge_past_ffs_clock(it.second, it.first.first, it.first.second);
}

// SILIMATE: a module's name spells out its parameter values, a type parameter's whole type
// included, so nested type parameters can make it megabytes long
static const size_t max_module_name_size = 4096;
static const size_t long_module_name_prefix = 256;

static std::string sha1_if_contain_spaces(std::string str)
{
	if(str.find_first_of(' ') != std::string::npos) {
		std::size_t open = str.find_first_of('(');
		std::size_t closed = str.find_last_of(')');
		if (open != std::string::npos && closed != std::string::npos) {
			std::string content = str.substr(open + 1, closed - open - 1);
			return str.substr(0, open + 1) + sha1(content) + str.substr(closed);
		} else {
			return sha1(str);
		}
	}
	// SILIMATE: keep the start of a very long name, then a hash of all of it
	if (str.size() > max_module_name_size)
		return str.substr(0, long_module_name_prefix) + "$" + sha1(str);
	return str;
}

void VerificImporter::recurse_mem_dimensions(RTLIL::Module *module, RTLIL::Memory *memory, Net *net, const char *&ascii_initdata, int max_bits_in_addr, const RTLIL::SigSpec &prefix, TypeRange *typeRange) {
	if (typeRange == nullptr)
		typeRange = net->GetOrigTypeRange();

	auto *nextRange = typeRange->GetNext();
	auto left = typeRange->LeftRangeBound();
	auto right = typeRange->RightRangeBound();
	bool is_up = left < right;

	// This dimension always occupies the same address bit field, so the number of low index
	// bits truncated away, and hence the index step per iteration, is loop-invariant.
	int max_bits = max_bits_in_addr - prefix.size();
	int extra_bits = int(typeRange->NumBits()) - max_bits; // NumBits() is unsigned; must go negative here
	int step = extra_bits > 0 ? (1 << extra_bits) : 1;
	auto last = is_up ? left + (right - left) / step * step : left - (left - right) / step * step;

	// Enumerating every word is only needed to hand out initdata one word at a time. Without
	// initdata the walk just locates the min/max address, and a non-negative index encodes
	// monotonically into this dimension's field, so both extremes sit at the first or last
	// index. Visiting only those turns an O(words) walk into O(2^dimensions): a 2**28-word
	// RAM took ~8 min here, almost all of it building per-word SigSpecs that were discarded.
	bool ends_only = ascii_initdata == nullptr && left >= 0 && right >= 0;

	for (auto i = left; is_up ? i <= right : i >= right; is_up ? i++ : i--) {
		// TODO verific can do u64
		auto i_start = i; // the extra_bits fixup below moves i off this iteration's index
		auto next_sig = SigSpec(Const(i, typeRange->NumBits()));
		if (extra_bits > 0) {
			next_sig = next_sig.extract_end(extra_bits);
			i = is_up ? i + (step - 1) : i - (step - 1);
		}
		next_sig.append(prefix);
		if (nextRange != nullptr && extra_bits < 0) {
			recurse_mem_dimensions(module, memory, net, ascii_initdata, max_bits_in_addr, next_sig, nextRange);
		} else {
			if (next_sig.size() != max_bits_in_addr) {
				// TODO verific can do u64
				log_error("Expected %d bits for addr but got %d!\n", max_bits_in_addr, next_sig.size());
			}
			Const initval = Const(State::Sx, memory->width);
			bool initval_valid = false;
			if (ascii_initdata) {
				for (int bit_idx = memory->width-1; bit_idx >= 0; bit_idx--) {
					if (*ascii_initdata == 0)
						break;
					if (*ascii_initdata == '0' || *ascii_initdata == '1') {
						initval.set(bit_idx, (*ascii_initdata == '0') ? State::S0 : State::S1);
						initval_valid = true;
					}
					ascii_initdata++;
				}
			}
			if (!next_sig.convertible_to_int())
				log_error("Address %s on RAM for identifier '%s' too wide!\n", log_signal(next_sig), net->Name());
			auto next_idx = next_sig.as_int();
			if (initval_valid) {
				RTLIL::Cell *cell = module->addCell(new_verific_id(net), ID($meminit));
				cell->parameters[ID::WORDS] = 1;
				cell->setPort(ID::ADDR, next_idx);
				cell->setPort(ID::DATA, initval);
				cell->parameters[ID::MEMID] = RTLIL::Const(memory->name.str());
				cell->parameters[ID::ABITS] = 32;
				cell->parameters[ID::WIDTH] = memory->width;
				cell->parameters[ID::PRIORITY] = RTLIL::Const(autoidx-1);
			}
			memory->start_offset = min(memory->start_offset, next_idx);
			memory->size = max(memory->size, next_idx);
		}

		// Jump to the final index; the words in between only ever mattered for initdata.
		// Every level does this independently, so all 2^dimensions address corners -- and
		// with them the true min and max -- are still visited.
		if (ends_only && i_start != last)
			i = is_up ? last - 1 : last + 1;
	}
}

void VerificImporter::import_netlist(RTLIL::Design *design, Netlist *nl, std::map<std::string,Netlist*> &nl_todo, bool norename)
{
	std::string netlist_name = nl->GetAtt(" \\top") || is_blackbox(nl) ? nl->CellBaseName() : nl->Owner()->Name();
	std::string module_name = netlist_name;
	std::string long_name; // SILIMATE: the whole name, when it is too long to keep

	if (nl->IsOperator() || nl->IsPrimitive()) {
		module_name = "$verific$" + module_name;
	} else {
		if (!norename && *nl->Name() && !is_blackbox(nl)) {
			module_name += "(";
			module_name += nl->Name();
			module_name += ")";
		}
		if (module_name.size() > max_module_name_size)
			long_name = module_name;
		module_name = "\\" + sha1_if_contain_spaces(module_name);
	}

	{
		Array ram_nets ;
		MapIter mem_mi;
		Net *mem_net;
		FOREACH_NET_OF_NETLIST(nl, mem_mi, mem_net)
		{
			if (!mem_net->IsRamNet()) continue ;

			if (mem_net->GetAtt("mem2reg"))
				ram_nets.Insert(mem_net) ;
		}
		unsigned i ;
		FOREACH_ARRAY_ITEM(&ram_nets, i, mem_net) {
			log("Bit blasting RAM for identifier '%s'\n", mem_net->Name());
			mem_net->BlastNet();
		}
		nl->RemoveDanglingLogic(0);
	}

	netlist = nl;
	rtl_binder.begin(nl); // SILIMATE

	if (design->has(module_name)) {
		if (!nl->IsOperator() && !is_blackbox(nl))
			log_cmd_error("Re-definition of module `%s'.\n", netlist_name);
		// SILIMATE: a blackbox is named without its parameters, so one box stands for every
		// parameter set; give it the ports each set adds (a split array's elements) or widens
		RTLIL::Module *box = design->module(module_name);
		if (!nl->IsOperator() && box->get_bool_attribute(ID::blackbox) &&
				box->get_string_attribute(ID(library)) == nl->Owner()->Owner()->Name()) {
			RTLIL::Design scratch;
			VerificImporter importer(mode_gates, mode_keep, mode_nosva, mode_sva_continue, mode_names, mode_verific, mode_autocover, mode_fullinit);
			std::map<std::string,Netlist*> todo;
			importer.import_netlist(&scratch, nl, todo, norename);
			RTLIL::Module *other = scratch.module(module_name);
			int changed = 0, base = GetSize(box->ports);
			for (auto name : other->ports) {
				RTLIL::Wire *theirs = other->wire(name), *ours = box->wire(name);
				if (!ours)
					box->addWire(name, theirs)->port_id += base;
				else if (ours->port_id && ours->width < theirs->width)
					ours->width = theirs->width;
				else
					continue;
				changed++;
			}
			if (changed) {
				log("Merged %d new or wider port(s) of %s into blackbox module %s.\n", changed, nl->Owner()->Name(), log_id(box));
				box->fixup_ports();
			}
			// and the parameters each set names
			for (auto param : other->avail_parameters)
				if (!box->avail_parameters.count(param)) {
					box->avail_parameters(param);
					box->parameter_default_values[param] = other->parameter_default_values.at(param);
				}
		}
		return;
	}

	module = new RTLIL::Module;
	module->name = module_name;
	design->add(module);

	uniquify_cache.clear();

	if (is_blackbox(nl)) {
		log("Importing blackbox module %s.\n", module);
		module->set_bool_attribute(ID::blackbox);
	} else {
		log("Importing module %s.\n", module);
	}
	import_attributes(module->attributes, nl, nl);
	if (module->name.isPublic())
		module->set_string_attribute(ID::hdlname, nl->CellBaseName());
	module->set_string_attribute(ID(library), nl->Owner()->Owner()->Name());
	// SILIMATE: the whole name, kept once: an attribute would be copied with the module, and into
	// each $scopeinfo cell flatten makes from it
	if (!long_name.empty())
		design->scratchpad_set_string("verific.long_name." + module->name.unescape(), long_name);
#ifdef VERIFIC_VHDL_SUPPORT
	if (nl->IsFromVhdl()) {
		NameSpace name_space(0);
		char *architecture_name = name_space.ReName(nl->Name()) ;
		module->set_string_attribute(ID(architecture), (architecture_name) ? architecture_name : nl->Name());
	}
#endif
	const char *param_name ;
	const char *param_value ;
	MapIter mi;
	Json::object type_params;
	int ordered = 0;
	FOREACH_PARAMETER_OF_NETLIST(nl, mi, param_name, param_value) {
		RTLIL::IdString param_id = verific_param_id(param_name, ordered);
		module->avail_parameters(param_id);
		const TypeRange *tr = nl->GetTypeRange(param_name) ;
		const char* type_name = (tr) ? tr->GetTypeName() : nullptr;
		module->parameter_default_values[param_id] = verific_const(type_name, param_value, nl);
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		// SILIMATE: a type parameter's value is its actual's text, which may not resolve where the
		// module is, so the type it resolved to is written out too
		if (tr && tr->IsTypeParameterType())
			type_params[param_name] = nl->IsFromVerilog() ? VerificTypeWriter().write(tr) : Json::object{{"why", "a VHDL type"}};
#endif
	}
	if (!type_params.empty())
		module->set_string_attribute(ID(type_params), Json(type_params).dump());

	SetIter si;
	MapIter mi2;
	Port *port;
	PortBus *portbus;
	Net *net;
	NetBus *netbus;
	Instance *inst;
	PortRef *pr;
	Att *attr;
	pool<Net*> empty_port_nets;

	FOREACH_ATTRIBUTE(nl, mi, attr) {
		if (!strcmp(attr->Key(), "noblackbox"))
			module->set_bool_attribute(ID::blackbox, false);
	}

	FOREACH_PORT_OF_NETLIST(nl, mi, port)
	{
		if (port->Bus())
			continue;

		if (port->GetAtt(" empty_port")) {
			if (port->GetNet())
				empty_port_nets.insert(port->GetNet());
			continue;
		}

		if (verific_verbose)
			log("  importing port %s.\n", port->Name());

		RTLIL::Wire *wire = module->addWire(new_verific_id(port));
		import_attributes(wire->attributes, port, nl, 1);

		wire->port_id = nl->IndexOf(port) + 1;

		if (port->GetDir() == DIR_INOUT || port->GetDir() == DIR_IN)
			wire->port_input = true;
		if (port->GetDir() == DIR_INOUT || port->GetDir() == DIR_OUT)
			wire->port_output = true;

		if (port->GetNet()) {
			net = port->GetNet();
			if (net_map.count(net) == 0)
				net_map[net] = wire;
			else if (wire->port_input)
				module->connect(net_map_at(net), wire);
			else
				module->connect(wire, net_map_at(net));
		}
	}

	FOREACH_PORTBUS_OF_NETLIST(nl, mi, portbus)
	{
		if (verific_verbose)
			log("  importing portbus %s.\n", portbus->Name());

		RTLIL::Wire *wire = module->addWire(new_verific_id(portbus), portbus->Size());
		wire->start_offset = min(portbus->LeftIndex(), portbus->RightIndex());
		wire->upto = portbus->IsUp();
		import_attributes(wire->attributes, portbus, nl, portbus->Size());
		if (portbus->Size() == 1)
			wire->set_bool_attribute(ID::single_bit_vector);
		SetIter si ;
		Port *port ;
		FOREACH_PORT_OF_PORTBUS(portbus, si, port) {
			wire->port_id = nl->IndexOf(port) + 1;
			import_attributes(wire->attributes, port->GetNet(), nl, portbus->Size());
			break;
		}
		bool portbus_input = portbus->GetDir() == DIR_INOUT || portbus->GetDir() == DIR_IN;
		if (portbus_input)
			wire->port_input = true;
		if (portbus->GetDir() == DIR_INOUT || portbus->GetDir() == DIR_OUT)
			wire->port_output = true;

		for (int i = portbus->LeftIndex();; i += portbus->IsUp() ? +1 : -1) {
			if (portbus->ElementAtIndex(i) && portbus->ElementAtIndex(i)->GetNet()) {
				bool bit_input = portbus_input;
				if (portbus->GetDir() == DIR_NONE)  {
					Port *p = portbus->ElementAtIndex(i);
					bit_input = p->GetDir() == DIR_INOUT || p->GetDir() == DIR_IN;
					if (bit_input)
						wire->port_input = true;
					if (p->GetDir() == DIR_INOUT || p->GetDir() == DIR_OUT)
						wire->port_output = true;
				}
				net = portbus->ElementAtIndex(i)->GetNet();
				int bitidx = wire->upto ? (wire->width - 1 - (i - wire->start_offset)) : (i - wire->start_offset);
				RTLIL::SigBit bit(wire, bitidx);
				if (net_map.count(net) == 0)
					net_map[net] = bit;
				else if (bit_input)
					module->connect(net_map_at(net), bit);
				else
					module->connect(bit, net_map_at(net));
			}
			if (i == portbus->RightIndex())
				break;
		}
	}

	module->fixup_ports();

	dict<Net*, char> init_nets;
	pool<Net*> anyconst_nets, anyseq_nets;
	pool<Net*> allconst_nets, allseq_nets;
	any_all_nets.clear();

	FOREACH_NET_OF_NETLIST(nl, mi, net)
	{
		if (empty_port_nets.count(net))
			continue;

		if (net->IsRamNet())
		{
			RTLIL::Memory *memory = new RTLIL::Memory;
			memory->name = RTLIL::escape_id(net->Name());
			log_assert(module->count_id(memory->name) == 0);
			module->memories[memory->name] = memory;
			import_attributes(memory->attributes, net, nl);

			// net->Size() returns a 64-bit count of the RAM's total bits. For very
			// large memories this exceeds 2^31, so these running totals must be kept
			// in 64-bit values; a 32-bit int would truncate (e.g. to 0), which then
			// set memory->width to 0 and tripped log_assert(width != 0) in opt_mem.
			// The final per-word width and word count still have to fit in RTLIL's
			// int fields (memory->width / memory->size); that is checked below.
			long long number_of_bits = net->Size();
			long long min_bits_in_word = number_of_bits;
			int max_bits_in_addr = 0;

			// get the size of each memory access
			FOREACH_PORTREF_OF_NET(net, si, pr) {
				auto *inst = pr->GetInst();
				int bits_in_word;
				if (inst->Type() == OPER_READ_PORT)
					bits_in_word = inst->OutputSize();
				else if (inst->Type() == OPER_WRITE_PORT || inst->Type() == OPER_CLOCKED_WRITE_PORT)
					bits_in_word = inst->Input2Size();
				else
					log_error("%sVerific RamNet %s is connected to unsupported instance type %s (%s).\n", announce_src_location(inst),
							net->Name(), inst->View()->Owner()->Name(), inst->Name());

				if (bits_in_word < min_bits_in_word) {
					min_bits_in_word = bits_in_word;
					max_bits_in_addr = inst->Input1Size();
				}
			}

			long long number_of_words = number_of_bits / min_bits_in_word;

			// memory->width and memory->size are ints in RTLIL (and memory->size is
			// later derived from int address bounds), so the per-word width and the
			// word count must each fit in an int. Bail out rather than silently
			// storing a truncated/corrupt value.
			if (min_bits_in_word > INT_MAX)
				log_error("Verific RamNet %s has a word width of %lld bits, which exceeds the maximum supported width of %d.\n",
						net->Name(), (long long)min_bits_in_word, INT_MAX);
			if (number_of_words > INT_MAX)
				log_error("Verific RamNet %s has %lld words, which exceeds the maximum supported size of %d.\n",
						net->Name(), (long long)number_of_words, INT_MAX);

			memory->width = (int)min_bits_in_word;
			memory->size = 0;
			memory->start_offset = INT_MAX;

			const char *ascii_initdata = net->GetWideInitialValue();
			if (ascii_initdata) {
				while (*ascii_initdata != 0 && *ascii_initdata != '\'')
					ascii_initdata++;
				if (*ascii_initdata == '\'')
					ascii_initdata++;
				if (*ascii_initdata != 0) {
					log_assert(*ascii_initdata == 'b');
					ascii_initdata++;
				}
			}

			// process initdata and fixup min/max address
			auto prefix = SigSpec();
			recurse_mem_dimensions(module, memory, net, ascii_initdata, max_bits_in_addr, prefix);

			auto min_idx = memory->start_offset;
			auto max_idx = memory->size;
			memory->size = max_idx - min_idx + 1;

			// sanity check we haven't shrunk the memory
			if (memory->size < number_of_words)
				log_error("Expected memory of size %lld words, but got %d for address range %d to %d (inclusive)\n", (long long)number_of_words, memory->size, min_idx, max_idx);

			// warn on oversize memories
			// TODO consider using a minimum ratio?
			if (memory->size > number_of_words) {
				float ratio = memory->size / (float)number_of_words;
				log_warning("RAM for identifier '%s' may be up to %.0f%% oversize due to addressing\n", net->Name(), (ratio-1)*100);
				log_debug("Expected memory of size %lld words, but got %d for address range %d to %d (inclusive)\n", (long long)number_of_words, memory->size, min_idx, max_idx);
			}
			continue;
		}

		if (net->GetInitialValue())
			init_nets[net] = net->GetInitialValue();

		const char *rand_const_attr = net->GetAttValue(" rand_const");
		const char *rand_attr = net->GetAttValue(" rand");

		const char *anyconst_attr = net->GetAttValue("anyconst");
		const char *anyseq_attr = net->GetAttValue("anyseq");

		const char *allconst_attr = net->GetAttValue("allconst");
		const char *allseq_attr = net->GetAttValue("allseq");

		if (rand_const_attr != nullptr && (!strcmp(rand_const_attr, "1") || !strcmp(rand_const_attr, "'1'"))) {
			anyconst_nets.insert(net);
			any_all_nets.insert(net);
		}
		else if (rand_attr != nullptr && (!strcmp(rand_attr, "1") || !strcmp(rand_attr, "'1'"))) {
			anyseq_nets.insert(net);
			any_all_nets.insert(net);
		}
		else if (anyconst_attr != nullptr && (!strcmp(anyconst_attr, "1") || !strcmp(anyconst_attr, "'1'"))) {
			anyconst_nets.insert(net);
			any_all_nets.insert(net);
		}
		else if (anyseq_attr != nullptr && (!strcmp(anyseq_attr, "1") || !strcmp(anyseq_attr, "'1'"))) {
			anyseq_nets.insert(net);
			any_all_nets.insert(net);
		}
		else if (allconst_attr != nullptr && (!strcmp(allconst_attr, "1") || !strcmp(allconst_attr, "'1'"))) {
			allconst_nets.insert(net);
			any_all_nets.insert(net);
		}
		else if (allseq_attr != nullptr && (!strcmp(allseq_attr, "1") || !strcmp(allseq_attr, "'1'"))) {
			allseq_nets.insert(net);
			any_all_nets.insert(net);
		}

		if (net_map.count(net)) {
			if (verific_verbose)
				log("  skipping net %s.\n", net->Name());
			continue;
		}

		if (net->Bus())
			continue;

		RTLIL::IdString wire_name = new_verific_id(net);

		if (verific_verbose)
			log("  importing net %s as %s.\n", net->Name(), wire_name.unescape());

		RTLIL::Wire *wire = module->addWire(wire_name);
		import_attributes(wire->attributes, net, nl, 1);

		net_map[net] = wire;
	}

	FOREACH_NETBUS_OF_NETLIST(nl, mi, netbus)
	{
		bool found_new_net = false;
		for (int i = netbus->LeftIndex();; i += netbus->IsUp() ? +1 : -1) {
			net = netbus->ElementAtIndex(i);
			if (net_map.count(net) == 0)
				found_new_net = true;
			if (i == netbus->RightIndex())
				break;
		}

		if (found_new_net)
		{
			RTLIL::IdString wire_name = new_verific_id(netbus);

			if (verific_verbose)
				log("  importing netbus %s as %s.\n", netbus->Name(), wire_name.unescape());

			RTLIL::Wire *wire = module->addWire(wire_name, netbus->Size());
			wire->start_offset = min(netbus->LeftIndex(), netbus->RightIndex());
			wire->upto = netbus->IsUp();
			MapIter mibus;
			FOREACH_NET_OF_NETBUS(netbus, mibus, net) {
				if (net)
					import_attributes(wire->attributes, net, nl, netbus->Size());
				break;
			}
			import_attributes(wire->attributes, netbus, nl, netbus->Size());
			if (netbus->Size() == 1)
				wire->set_bool_attribute(ID::single_bit_vector);

			RTLIL::Const initval = Const(State::Sx, GetSize(wire));
			bool initval_valid = false;

			for (int i = netbus->LeftIndex();; i += netbus->IsUp() ? +1 : -1)
			{
				if (netbus->ElementAtIndex(i))
				{
					int bitidx = wire->upto ? (wire->width - 1 - (i - wire->start_offset)) : (i - wire->start_offset);
					net = netbus->ElementAtIndex(i);
					RTLIL::SigBit bit(wire, bitidx);

					if (init_nets.count(net)) {
						if (init_nets.at(net) == '0')
							initval.set(bitidx, State::S0);
						if (init_nets.at(net) == '1')
							initval.set(bitidx, State::S1);
						initval_valid = true;
						init_nets.erase(net);
					}

					if (net_map.count(net) == 0)
						net_map[net] = bit;
					else
						module->connect(bit, net_map_at(net));
				}

				if (i == netbus->RightIndex())
					break;
			}

			if (initval_valid)
				wire->attributes[ID::init] = initval;
		}
		else
		{
			if (verific_verbose)
				log("  skipping netbus %s.\n", netbus->Name());
		}

		SigSpec anyconst_sig;
		SigSpec anyseq_sig;
		SigSpec allconst_sig;
		SigSpec allseq_sig;

		for (int i = netbus->RightIndex();; i += netbus->IsUp() ? -1 : +1) {
			net = netbus->ElementAtIndex(i);
			if (net != nullptr && anyconst_nets.count(net)) {
				anyconst_sig.append(net_map_at(net));
				anyconst_nets.erase(net);
			}
			if (net != nullptr && anyseq_nets.count(net)) {
				anyseq_sig.append(net_map_at(net));
				anyseq_nets.erase(net);
			}
			if (net != nullptr && allconst_nets.count(net)) {
				allconst_sig.append(net_map_at(net));
				allconst_nets.erase(net);
			}
			if (net != nullptr && allseq_nets.count(net)) {
				allseq_sig.append(net_map_at(net));
				allseq_nets.erase(net);
			}
			if (i == netbus->LeftIndex())
				break;
		}

		if (GetSize(anyconst_sig))
			module->connect(anyconst_sig, module->Anyconst(new_verific_id(netbus), GetSize(anyconst_sig)));

		if (GetSize(anyseq_sig))
			module->connect(anyseq_sig, module->Anyseq(new_verific_id(netbus), GetSize(anyseq_sig)));

		if (GetSize(allconst_sig))
			module->connect(allconst_sig, module->Allconst(new_verific_id(netbus), GetSize(allconst_sig)));

		if (GetSize(allseq_sig))
			module->connect(allseq_sig, module->Allseq(new_verific_id(netbus), GetSize(allseq_sig)));
	}

	for (auto it : init_nets)
	{
		Const initval;
		SigBit bit = net_map_at(it.first);
		log_assert(bit.wire);

		if (bit.wire->attributes.count(ID::init))
			initval = bit.wire->attributes.at(ID::init);

		if (GetSize(initval) < GetSize(bit.wire))
			initval.resize(GetSize(bit.wire), State::Sx);

		if (it.second == '0')
			initval.set(bit.offset, State::S0);
		if (it.second == '1')
			initval.set(bit.offset, State::S1);

		bit.wire->attributes[ID::init] = initval;
	}

	for (auto net : anyconst_nets)
		module->connect(net_map_at(net), module->Anyconst(new_verific_id(net)));

	for (auto net : anyseq_nets)
		module->connect(net_map_at(net), module->Anyseq(new_verific_id(net)));

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	pool<Instance*> sva_asserts;
	pool<Instance*> sva_assumes;
	pool<Instance*> sva_covers;
	pool<Instance*> sva_triggers;
	pool<RTLIL::Cell*> past_ffs;
#endif

	FOREACH_INSTANCE_OF_NETLIST(nl, mi, inst)
	{
		RTLIL::IdString inst_name = new_verific_id(inst);

		if (verific_verbose)
			log("  importing cell %s (%s) as %s.\n", inst->Name(), inst->View()->Owner()->Name(), inst_name.unescape());

		if (mode_verific)
			goto import_verific_cells;

		if (inst->Type() == PRIM_PWR) {
			module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S1);
			continue;
		}

		if (inst->Type() == PRIM_GND) {
			module->connect(net_map_at(inst->GetOutput()), RTLIL::State::S0);
			continue;
		}

		if (inst->Type() == PRIM_BUF) {
			auto outnet = inst->GetOutput();
			if (!any_all_nets.count(outnet))
				module->addBufGate(inst_name, net_map_at(inst->GetInput()), net_map_at(outnet));
			continue;
		}

		if (inst->Type() == PRIM_X) {
			module->connect(net_map_at(inst->GetOutput()), RTLIL::State::Sx);
			continue;
		}

		if (inst->Type() == PRIM_Z) {
			module->connect(net_map_at(inst->GetOutput()), RTLIL::State::Sz);
			continue;
		}

		if (inst->Type() == OPER_READ_PORT)
		{
			RTLIL::Memory *memory = module->memories.at(RTLIL::escape_id(inst->GetInput()->Name()), nullptr);
			if (!memory)
				log_error("%sMemory net '%s' missing, possibly no driver, use verific -flatten.\n", announce_src_location(inst), inst->GetInput()->Name());

			int numchunks = int(inst->OutputSize()) / memory->width;
			int chunksbits = ceil_log2(numchunks);

			for (int i = 0; i < numchunks; i++)
			{
				RTLIL::SigSpec addr = {operatorInput1(inst), RTLIL::Const(i, chunksbits)};
				RTLIL::SigSpec data = operatorOutput(inst).extract(i * memory->width, memory->width);

				RTLIL::Cell *cell = module->addCell(numchunks == 1 ? inst_name :
						RTLIL::IdString(stringf("%s_%d", inst_name, i)), ID($memrd));
				cell->parameters[ID::MEMID] = memory->name.str();
				cell->parameters[ID::CLK_ENABLE] = false;
				cell->parameters[ID::CLK_POLARITY] = true;
				cell->parameters[ID::TRANSPARENT] = false;
				cell->parameters[ID::ABITS] = GetSize(addr);
				cell->parameters[ID::WIDTH] = GetSize(data);
				import_attributes(cell->attributes, inst);
				cell->setPort(ID::CLK, RTLIL::State::Sx);
				cell->setPort(ID::EN, RTLIL::State::Sx);
				cell->setPort(ID::ADDR, addr);
				cell->setPort(ID::DATA, data);
			}
			continue;
		}

		if (inst->Type() == OPER_WRITE_PORT || inst->Type() == OPER_CLOCKED_WRITE_PORT)
		{
			RTLIL::Memory *memory = module->memories.at(RTLIL::escape_id(inst->GetOutput()->Name()), nullptr);
			if (!memory)
				log_error("%sMemory net '%s' missing, possibly no driver, use verific -flatten.\n", announce_src_location(inst), inst->GetInput()->Name());
			int numchunks = int(inst->Input2Size()) / memory->width;
			int chunksbits = ceil_log2(numchunks);

			for (int i = 0; i < numchunks; i++)
			{
				RTLIL::SigSpec addr = {operatorInput1(inst), RTLIL::Const(i, chunksbits)};
				RTLIL::SigSpec data = operatorInput2(inst).extract(i * memory->width, memory->width);

				RTLIL::Cell *cell = module->addCell(numchunks == 1 ? inst_name :
						RTLIL::IdString(stringf("%s_%d", inst_name, i)), ID($memwr));
				cell->parameters[ID::MEMID] = memory->name.str();
				cell->parameters[ID::CLK_ENABLE] = false;
				cell->parameters[ID::CLK_POLARITY] = true;
				cell->parameters[ID::PRIORITY] = 0;
				cell->parameters[ID::ABITS] = GetSize(addr);
				cell->parameters[ID::WIDTH] = GetSize(data);
				import_attributes(cell->attributes, inst);
				cell->setPort(ID::EN, RTLIL::SigSpec(net_map_at(inst->GetControl())).repeat(GetSize(data)));
				cell->setPort(ID::CLK, RTLIL::State::S0);
				cell->setPort(ID::ADDR, addr);
				cell->setPort(ID::DATA, data);

				if (inst->Type() == OPER_CLOCKED_WRITE_PORT) {
					cell->parameters[ID::CLK_ENABLE] = true;
					cell->setPort(ID::CLK, net_map_at(inst->GetClock()));
				}
			}
			continue;
		}

		if (!mode_gates) {
			if (import_netlist_instance_cells(inst, inst_name))
				continue;
			if (inst->IsOperator() && !verific_sva_prims.count(inst->Type()))
				log_warning("%sUnsupported Verific operator: %s (fallback to gate level implementation provided by verific)\n", announce_src_location(inst), inst->View()->Owner()->Name());
		} else {
			if (import_netlist_instance_gates(inst, inst_name))
				continue;
		}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		if (inst->Type() == PRIM_SVA_ASSERT || inst->Type() == PRIM_SVA_IMMEDIATE_ASSERT)
			sva_asserts.insert(inst);

		if (inst->Type() == PRIM_SVA_ASSUME || inst->Type() == PRIM_SVA_IMMEDIATE_ASSUME || inst->Type() == PRIM_SVA_RESTRICT)
			sva_assumes.insert(inst);

		if (inst->Type() == PRIM_SVA_COVER || inst->Type() == PRIM_SVA_IMMEDIATE_COVER)
			sva_covers.insert(inst);

		if (inst->Type() == PRIM_SVA_TRIGGERED)
			sva_triggers.insert(inst);

		if (inst->Type() == OPER_SVA_STABLE)
		{
			VerificClocking clocking(this, inst->GetInput2Bit(0));
			log_assert(clocking.disable_sig == State::S0);
			log_assert(clocking.body_net == nullptr);

			log_assert(inst->Input1Size() == inst->OutputSize());

			unsigned width = inst->Input1Size();

			SigSpec sig_d, sig_dx, sig_qx, sig_o, sig_ox;
			sig_dx = module->addWire(new_verific_id_suffix(inst_name, "dx"), width * 2);
			sig_qx = module->addWire(new_verific_id_suffix(inst_name, "qx"), width * 2);
			sig_ox = module->addWire(new_verific_id_suffix(inst_name, "ox"), width * 2);

			for (int i = int(width)-1; i >= 0; i--){
				sig_d.append(net_map_at(inst->GetInput1Bit(i)));
				sig_o.append(net_map_at(inst->GetOutputBit(i)));
			}

			if (verific_verbose) {
				for (unsigned i = 0; i < width; i++) {
					log("    NEX with A=%s, B=0, Y=%s.\n",
							log_signal(sig_d[i]), log_signal(sig_dx[i]));
					log("    EQX with A=%s, B=1, Y=%s.\n",
							log_signal(sig_d[i]), log_signal(sig_dx[i + width]));
				}
				log("    %sedge FF with D=%s, Q=%s, C=%s.\n", clocking.posedge ? "pos" : "neg",
						log_signal(sig_dx), log_signal(sig_qx), log_signal(clocking.clock_sig));
				log("    XNOR with A=%s, B=%s, Y=%s.\n",
						log_signal(sig_dx), log_signal(sig_qx), log_signal(sig_ox));
				log("    AND with A=%s, B=%s, Y=%s.\n",
						log_signal(sig_ox.extract(0, width)), log_signal(sig_ox.extract(width, width)), log_signal(sig_o));
			}

			for (unsigned i = 0; i < width; i++) {
				module->addNex(new_verific_id(inst), sig_d[i], State::S0, sig_dx[i]);
				module->addEqx(new_verific_id(inst), sig_d[i], State::S1, sig_dx[i + width]);
			}

			Const qx_init = Const(State::S1, width);
			qx_init.resize(2 * width, State::S0);

			clocking.addDff(new_verific_id(inst), sig_dx, sig_qx, qx_init);
			module->addXnor(new_verific_id(inst), sig_dx, sig_qx, sig_ox);

			module->addAnd(new_verific_id(inst), sig_ox.extract(0, width), sig_ox.extract(width, width), sig_o);

			if (!mode_keep)
				continue;
		}

		if (inst->Type() == PRIM_SVA_STABLE)
		{
			VerificClocking clocking(this, inst->GetInput2());
			log_assert(clocking.disable_sig == State::S0);
			log_assert(clocking.body_net == nullptr);

			SigSpec sig_d = net_map_at(inst->GetInput1());
			SigSpec sig_o = net_map_at(inst->GetOutput());
			SigSpec sig_dx = module->addWire(new_verific_id_suffix(inst_name, "dx"), 2);
			SigSpec sig_qx = module->addWire(new_verific_id_suffix(inst_name, "qx"), 2);

			if (verific_verbose) {
				log("    NEX with A=%s, B=0, Y=%s.\n",
						log_signal(sig_d), log_signal(sig_dx[0]));
				log("    EQX with A=%s, B=1, Y=%s.\n",
						log_signal(sig_d), log_signal(sig_dx[1]));
				log("    %sedge FF with D=%s, Q=%s, C=%s.\n", clocking.posedge ? "pos" : "neg",
						log_signal(sig_dx), log_signal(sig_qx), log_signal(clocking.clock_sig));
				log("    EQ with A=%s, B=%s, Y=%s.\n",
						log_signal(sig_dx), log_signal(sig_qx), log_signal(sig_o));
			}

			module->addNex(new_verific_id(inst), sig_d, State::S0, sig_dx[0]);
			module->addEqx(new_verific_id(inst), sig_d, State::S1, sig_dx[1]);

			clocking.addDff(new_verific_id(inst), sig_dx, sig_qx, Const(1, 2));
			module->addEq(new_verific_id(inst), sig_dx, sig_qx, sig_o);

			if (!mode_keep)
				continue;
		}

		if (inst->Type() == PRIM_SVA_PAST)
		{
			VerificClocking clocking(this, inst->GetInput2());
			log_assert(clocking.disable_sig == State::S0);
			log_assert(clocking.body_net == nullptr);

			SigBit sig_d = net_map_at(inst->GetInput1());
			SigBit sig_q = net_map_at(inst->GetOutput());

			if (verific_verbose)
				log("    %sedge FF with D=%s, Q=%s, C=%s.\n", clocking.posedge ? "pos" : "neg",
						log_signal(sig_d), log_signal(sig_q), log_signal(clocking.clock_sig));

			past_ffs.insert(clocking.addDff(new_verific_id(inst), sig_d, sig_q));

			if (!mode_keep)
				continue;
		}

		if ((inst->Type() == PRIM_SVA_ROSE || inst->Type() == PRIM_SVA_FELL))
		{
			VerificClocking clocking(this, inst->GetInput2());
			log_assert(clocking.disable_sig == State::S0);
			log_assert(clocking.body_net == nullptr);

			SigBit sig_d = net_map_at(inst->GetInput1());
			SigBit sig_o = net_map_at(inst->GetOutput());
			SigBit sig_q = module->addWire(new_verific_id_suffix(inst_name, "q"));
			SigBit sig_d_no_x = module->addWire(new_verific_id_suffix(inst_name, "d_no_x"));

			if (verific_verbose) {
				log("    EQX with A=%s, B=%d, Y=%s.\n",
						log_signal(sig_d), inst->Type() == PRIM_SVA_ROSE, log_signal(sig_d_no_x));
				log("    %sedge FF with D=%s, Q=%s, C=%s.\n", clocking.posedge ? "pos" : "neg",
						log_signal(sig_d_no_x), log_signal(sig_q), log_signal(clocking.clock_sig));
				log("    EQ with A={%s, %s}, B={0, 1}, Y=%s.\n",
						log_signal(sig_q), log_signal(sig_d_no_x), log_signal(sig_o));
			}

			module->addEqx(new_verific_id(inst), sig_d, inst->Type() == PRIM_SVA_ROSE ? State::S1 : State::S0, sig_d_no_x);
			clocking.addDff(new_verific_id(inst), sig_d_no_x, sig_q, State::S0);
			module->addEq(new_verific_id(inst), {sig_q, sig_d_no_x}, Const(1, 2), sig_o);

			if (!mode_keep)
				continue;
		}
#endif

#ifdef YOSYSHQ_VERIFIC_API_VERSION
		if (inst->Type() == PRIM_YOSYSHQ_INITSTATE)
		{
			if (verific_verbose)
				log("   adding YosysHQ init state\n");
			SigBit initstate = module->Initstate(new_verific_id(inst));
			SigBit sig_o = net_map_at(inst->GetOutput());
			module->connect(sig_o, initstate);

			if (!mode_keep)
				continue;
		}
#endif

		if (!mode_keep && verific_sva_prims.count(inst->Type())) {
			if (verific_verbose)
				log("    skipping SVA cell in non k-mode\n");
			continue;
		}

		if (inst->Type() == PRIM_HDL_ASSERTION)
		{
			SigBit cond = net_map_at(inst->GetInput());

			if (verific_verbose)
				log("    assert condition %s.\n", log_signal(cond));

			Cell *cell = module->addAssert(new_verific_id(inst), cond, State::S1);
			import_attributes(cell->attributes, inst);
			continue;
		}

		if (inst->IsPrimitive())
		{
			if (!mode_keep && !mode_blackbox_prims)
				log_error("%sUnsupported Verific primitive %s of type %s\n", announce_src_location(inst), inst->Name(), inst->View()->Owner()->Name());

			if (!verific_sva_prims.count(inst->Type()))
				log_warning("%sUnsupported Verific primitive %s of type %s\n", announce_src_location(inst), inst->Name(), inst->View()->Owner()->Name());
		}

	import_verific_cells:
		std::string inst_type = is_blackbox(inst->View()) ? inst->View()->CellBaseName() : inst->View()->Owner()->Name();

		// SILIMATE: queue a blackbox's every parameter set, which import_netlist merges into one box
		nl_todo[inst->View()->Owner()->Name()] = inst->View();

		if (inst->View()->IsOperator() || inst->View()->IsPrimitive()) {
			inst_type = "$verific$" + inst_type;
		} else {
			if (*inst->View()->Name() && !is_blackbox(inst->View())) {
				inst_type += "(";
				inst_type += inst->View()->Name();
				inst_type += ")";
			}
			inst_type = "\\" + sha1_if_contain_spaces(inst_type);
		}

		RTLIL::Cell *cell = module->addCell(inst_name, inst_type);
		import_attributes(cell->attributes, inst);

		if (inst->IsPrimitive() && (mode_keep || mode_blackbox_prims))
			cell->attributes[ID::keep] = 1;

		dict<IdString, vector<SigBit>> cell_port_conns;

		if (verific_verbose)
			log("    ports in verific db:\n");

		const char *param_name ;
		const char *param_value ;
		if (is_blackbox(inst->View())) {
			int inst_ordered = 0;
			FOREACH_PARAMETER_OF_INST(inst, mi2, param_name, param_value) {
				const TypeRange *tr = inst->View()->GetTypeRange(param_name) ;
				const char* type_name = (tr) ? tr->GetTypeName() : nullptr;
				cell->setParam(verific_param_id(param_name, inst_ordered), verific_const(type_name, param_value, inst->View()));
			}
		}

		FOREACH_PORTREF_OF_INST(inst, mi2, pr) {
			if (pr->GetPort()->GetAtt(" empty_port"))
				continue;
			if (verific_verbose)
				log("      .%s(%s)\n", pr->GetPort()->Name(), pr->GetNet()->Name());
			const char *port_name = pr->GetPort()->Name();
			int port_offset = 0;
			if (pr->GetPort()->Bus()) {
				port_name = pr->GetPort()->Bus()->Name();
				int msb_index = pr->GetPort()->Bus()->LeftIndex();
				int lsb_index = pr->GetPort()->Bus()->RightIndex();
				int index_of_port = pr->GetPort()->Bus()->IndexOf(pr->GetPort());
				port_offset =  index_of_port - min(msb_index, lsb_index);
				// In cases where the msb order is flipped we need to make sure
				// that the indicies match LSB = 0 order to match the std::vector
				// to SigSpec LSB = 0 precondition.
				if (lsb_index > msb_index) {
					port_offset = abs(port_offset - (lsb_index - min(msb_index, lsb_index)));
				}
			}
			IdString port_name_id = RTLIL::escape_id(port_name);
			auto &sigvec = cell_port_conns[port_name_id];
			if (GetSize(sigvec) <= port_offset) {
				SigSpec zwires = module->addWire(new_verific_id_suffix(inst_name, "zwires"), port_offset+1-GetSize(sigvec));
				for (auto bit : zwires)
					sigvec.push_back(bit);
			}
			sigvec[port_offset] = net_map_at(pr->GetNet());
		}

		if (verific_verbose)
			log("    ports in yosys db:\n");

		for (auto &it : cell_port_conns) {
			if (verific_verbose)
				log("      .%s(%s)\n", it.first.unescape(), log_signal(it.second));
			cell->setPort(it.first, it.second);
		}
	}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	if (!mode_nosva)
	{
		for (auto inst : sva_asserts) {
			if (mode_autocover)
				verific_import_sva_cover(this, inst);
			verific_import_sva_assert(this, inst);
		}

		for (auto inst : sva_assumes)
			verific_import_sva_assume(this, inst);

		for (auto inst : sva_covers)
			verific_import_sva_cover(this, inst);

		for (auto inst : sva_triggers)
			verific_import_sva_trigger(this, inst);

		merge_past_ffs(past_ffs);
	}
#endif

	if (!mode_fullinit)
	{
		pool<SigBit> non_ff_bits;
		CellTypes ff_types;

		ff_types.setup_internals_ff();
		ff_types.setup_stdcells_mem();

		for (auto cell : module->cells())
		{
			if (ff_types.cell_known(cell->type))
				continue;

			for (auto conn : cell->connections())
			{
				if (!cell->output(conn.first))
					continue;

				for (auto bit : conn.second)
					if (bit.wire != nullptr)
						non_ff_bits.insert(bit);
			}
		}

		for (auto wire : module->wires())
		{
			if (!wire->attributes.count(ID::init))
				continue;

			Const &initval = wire->attributes.at(ID::init);
			for (int i = 0; i < GetSize(initval); i++)
			{
				if (initval[i] != State::S0 && initval[i] != State::S1)
					continue;

				if (non_ff_bits.count(SigBit(wire, i)))
					initval.set(i, State::Sx);
			}

			if (wire->port_input) {
				wire->attributes[ID::defaultvalue] = Const(initval);
				wire->attributes.erase(ID::init);
			} else if (initval.is_fully_undef())
				wire->attributes.erase(ID::init);
		}
	}

	if (num_sva_continue) {
		log_warning("Encountered %d items containing unsupported SVA!\n", num_sva_continue);
		log_warning("Unsupported SVA imported as 'x and marked using the `unsupported_sva' attribute due to -sva-continue-on-err.\n");
	}
	num_sva_continue = 0;
	rtl_binder.finish(module); // SILIMATE
}

// ==================================================================

VerificClocking::VerificClocking(VerificImporter *importer, Net *net, bool sva_at_only YS_MAYBE_UNUSED)
{
	module = importer->module;

	log_assert(importer != nullptr);
	log_assert(net != nullptr);

	Instance *inst = net->Driver();

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	// Detect condition expression in sva_at_only mode
	if (sva_at_only)
	do {
		Instance *inst_mux = net->Driver();
		if (inst_mux == nullptr || inst_mux->Type() != PRIM_MUX)
			break;

		bool pwr1 = inst_mux->GetInput1()->IsPwr();
		bool pwr2 = inst_mux->GetInput2()->IsPwr();

		if (!pwr1 && !pwr2)
			break;

		Net *sva_net = pwr1 ? inst_mux->GetInput2() : inst_mux->GetInput1();
		if (!verific_is_sva_net(importer, sva_net))
			break;

		inst = sva_net->Driver();
		cond_net = inst_mux->GetControl();
		cond_pol = pwr1;
	} while (0);

	if (inst != nullptr && inst->Type() == PRIM_SVA_AT)
	{
		net = inst->GetInput1();
		body_net = inst->GetInput2();

		inst = net->Driver();

		Instance *body_inst = body_net->Driver();
		if (body_inst != nullptr && body_inst->Type() == PRIM_SVA_DISABLE_IFF) {
			disable_net = body_inst->GetInput1();
			disable_sig = importer->net_map_at(disable_net);
			body_net = body_inst->GetInput2();
		}
	}
	else
	{
		if (sva_at_only)
			return;
	}

	// Use while() instead of if() to work around VIPER #13453
	while (inst != nullptr && inst->Type() == PRIM_SVA_POSEDGE)
	{
		net = inst->GetInput();
		inst = net->Driver();;
	}
#endif
	if (inst != nullptr && inst->Type() == PRIM_INV)
	{
		net = inst->GetInput();
		inst = net->Driver();;
		posedge = false;
	}

	// Detect clock-enable circuit
	do {
		if (inst == nullptr || inst->Type() != PRIM_AND)
			break;

		Net *net_dlatch = inst->GetInput1();
		Instance *inst_dlatch = net_dlatch->Driver();

		if (inst_dlatch == nullptr || inst_dlatch->Type() != PRIM_DLATCHRS)
			break;

		if (!inst_dlatch->GetSet()->IsGnd() || !inst_dlatch->GetReset()->IsGnd())
			break;

		Net *net_enable = inst_dlatch->GetInput();
		Net *net_not_clock = inst_dlatch->GetControl();

		if (net_enable == nullptr || net_not_clock == nullptr)
			break;

		Instance *inst_not_clock = net_not_clock->Driver();

		if (inst_not_clock == nullptr || inst_not_clock->Type() != PRIM_INV)
			break;

		Net *net_clock1 = inst_not_clock->GetInput();
		Net *net_clock2 = inst->GetInput2();

		if (net_clock1 == nullptr || net_clock1 != net_clock2)
			break;

		enable_net = net_enable;
		enable_sig = importer->net_map_at(enable_net);

		net = net_clock1;
		inst = net->Driver();;
	} while (0);

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	// Detect condition expression
	do {
		if (body_net == nullptr)
			break;

		Instance *inst_mux = body_net->Driver();

		if (inst_mux == nullptr || inst_mux->Type() != PRIM_MUX)
			break;

		bool pwr1 = inst_mux->GetInput1()->IsPwr();
		bool pwr2 = inst_mux->GetInput2()->IsPwr();

		if (!pwr1 && !pwr2)
			break;

		Net *sva_net = pwr1 ? inst_mux->GetInput2() : inst_mux->GetInput1();
		if (!verific_is_sva_net(importer, sva_net))
			break;

		body_net = sva_net;
		cond_net = inst_mux->GetControl();
		cond_pol = pwr1;
	} while (0);
#endif

	clock_net = net;
	clock_sig = importer->net_map_at(clock_net);

	const char *gclk_attr = clock_net->GetAttValue("gclk");
	if (gclk_attr != nullptr && (!strcmp(gclk_attr, "1") || !strcmp(gclk_attr, "'1'")))
		gclk = true;
}

Cell *VerificClocking::addDff(IdString name, SigSpec sig_d, SigSpec sig_q, Const init_value)
{
	log_assert(GetSize(sig_d) == GetSize(sig_q));

	auto set_init_attribute = [&](SigSpec &s) {
		if (GetSize(init_value) == 0)
			return;
		log_assert(GetSize(s) == GetSize(init_value));
		if (s.is_wire()) {
			s.as_wire()->attributes[ID::init] = init_value;
		} else {
			Wire *w = module->addWire(NEW_ID4_SUFFIX("w"), GetSize(s));
			w->attributes[ID::init] = init_value;
			module->connect(s, w);
			s = w;
		}
	};

	if (enable_sig != State::S1)
		sig_d = module->Mux(NEW_ID4_SUFFIX("d"), sig_q, sig_d, enable_sig);

	if (disable_sig != State::S0) {
		log_assert(GetSize(sig_q) == GetSize(init_value));

		if (gclk) {
			Wire *pre_d = module->addWire(NEW_ID4_SUFFIX("pre_d"), GetSize(sig_d));
			Wire *post_q_w = module->addWire(NEW_ID4_SUFFIX("post_q_w"), GetSize(sig_q));

			Const initval(State::Sx, GetSize(sig_q));
			int offset = 0;
			for (auto c : sig_q.chunks()) {
				if (c.wire && c.wire->attributes.count(ID::init)) {
					Const val = c.wire->attributes.at(ID::init);
					for (int i = 0; i < GetSize(c); i++)
						initval.set(offset+i, val[c.offset+i]);
				}
				offset += GetSize(c);
			}

			if (!initval.is_fully_undef())
				post_q_w->attributes[ID::init] = initval;

			module->addMux(NEW_ID4_SUFFIX("pre_d_mux"), sig_d, init_value, disable_sig, pre_d);
			module->addMux(NEW_ID4_SUFFIX("q_mux"), post_q_w, init_value, disable_sig, sig_q);

			SigSpec post_q(post_q_w);
			set_init_attribute(post_q);
			return module->addFf(name, pre_d, post_q);
		}

		set_init_attribute(sig_q);
		return module->addAdff(name, clock_sig, disable_sig, sig_d, sig_q, init_value, posedge);
	}

	if (gclk) {
		set_init_attribute(sig_q);
		return module->addFf(name, sig_d, sig_q);
	}

	set_init_attribute(sig_q);
	return module->addDff(name, clock_sig, sig_d, sig_q, posedge);
}

Cell *VerificClocking::addAdff(IdString name, RTLIL::SigSpec sig_arst, SigSpec sig_d, SigSpec sig_q, Const arst_value)
{
	log_assert(gclk == false);
	log_assert(disable_sig == State::S0);

	// FIXME: Adffe
	if (enable_sig != State::S1)
		sig_d = module->Mux(NEW_ID4_SUFFIX("en"), sig_q, sig_d, enable_sig);

	return module->addAdff(name, clock_sig, sig_arst, sig_d, sig_q, arst_value, posedge);
}

Cell *VerificClocking::addDffsr(IdString name, RTLIL::SigSpec sig_set, RTLIL::SigSpec sig_clr, SigSpec sig_d, SigSpec sig_q)
{
	log_assert(gclk == false);
	log_assert(disable_sig == State::S0);

	// FIXME: Dffsre
	if (enable_sig != State::S1)
		sig_d = module->Mux(NEW_ID4_SUFFIX("en"), sig_q, sig_d, enable_sig);

	return module->addDffsr(name, clock_sig, sig_set, sig_clr, sig_d, sig_q, posedge);
}

Cell *VerificClocking::addAldff(IdString name, RTLIL::SigSpec sig_aload, RTLIL::SigSpec sig_adata, SigSpec sig_d, SigSpec sig_q)
{
	log_assert(disable_sig == State::S0);

	// FIXME: Aldffe
	if (enable_sig != State::S1)
		sig_d = module->Mux(NEW_ID4_SUFFIX("en"), sig_q, sig_d, enable_sig);

	if (gclk) {
		Wire *pre_d = module->addWire(NEW_ID4_SUFFIX("pre_d"), GetSize(sig_d));
		Wire *post_q = module->addWire(NEW_ID4_SUFFIX("post_q"), GetSize(sig_q));

		Const initval(State::Sx, GetSize(sig_q));
		int offset = 0;
		for (auto c : sig_q.chunks()) {
			if (c.wire && c.wire->attributes.count(ID::init)) {
				Const val = c.wire->attributes.at(ID::init);
				for (int i = 0; i < GetSize(c); i++)
					initval.set(offset+i, val[c.offset+i]);
			}
			offset += GetSize(c);
		}

		if (!initval.is_fully_undef())
			post_q->attributes[ID::init] = initval;

		module->addMux(NEW_ID4_SUFFIX("pre_d_mux"), sig_d, sig_adata, sig_aload, pre_d);
		module->addMux(NEW_ID4_SUFFIX("q_mux"), post_q, sig_adata, sig_aload, sig_q);

		return module->addFf(name, pre_d, post_q);
	}

	return module->addAldff(name, clock_sig, sig_aload, sig_d, sig_q, sig_adata, posedge);
}

// ==================================================================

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

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
static msg_type_t prev_1063;
#endif
#ifdef VERIFIC_VHDL_SUPPORT
static msg_type_t prev_1240 ;
static msg_type_t prev_1241 ;
#endif
void save_blackbox_msg_state()
{
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	prev_1063 = Message::GetMessageType("VERI-1063") ;
	Message::SetMessageType("VERI-1063", VERIFIC_INFO);
#endif
#ifdef VERIFIC_VHDL_SUPPORT
	prev_1240 = Message::GetMessageType("VHDL-1240") ;
	prev_1241 = Message::GetMessageType("VHDL-1241") ;
	Message::SetMessageType("VHDL-1240", VERIFIC_INFO);
	Message::SetMessageType("VHDL-1241", VERIFIC_INFO);
#endif
}

void restore_blackbox_msg_state()
{
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	Message::ClearMessageType("VERI-1063") ;
	if (Message::GetMessageType("VERI-1063")!=prev_1063)
		Message::SetMessageType("VERI-1063", prev_1063);
#endif
#ifdef VERIFIC_VHDL_SUPPORT
	Message::ClearMessageType("VHDL-1240") ;
	Message::ClearMessageType("VHDL-1241") ;
	if (Message::GetMessageType("VHDL-1240")!=prev_1240)
		Message::SetMessageType("VHDL-1240", prev_1240);
	if (Message::GetMessageType("VHDL-1241")!=prev_1241)
		Message::SetMessageType("VHDL-1241", prev_1241);
#endif
}

void import_all(const char* work, std::map<std::string,Netlist*> *nl_todo, Map *parameters, bool show_message, std::string ppfile YS_MAYBE_UNUSED)
{
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	apply_force_ram_signals(work); // SILIMATE
	verific_resolve_class_type_params(); // SILIMATE: C#(A)::x reached through C's type parameter
#endif
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
	save_blackbox_msg_state();
	VerificExtensions::ElaborateAndRewrite(work, parameters);
	verific_error_msg.clear();
	restore_blackbox_msg_state();
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	if (!ppfile.empty())
		veri_file::PrettyPrint(ppfile.c_str(), nullptr, work);
#endif

	Array vhdl_libs;
#ifdef VERIFIC_VHDL_SUPPORT
	VhdlLibrary *vhdl_lib = vhdl_file::GetLibrary(work, 1);
	if (vhdl_lib) vhdl_libs.InsertLast(vhdl_lib);
#endif
	Array veri_libs;
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	VeriLibrary *veri_lib = veri_file::GetLibrary(work, 1);
	if (veri_lib) veri_libs.InsertLast(veri_lib);
#endif

#ifdef VERIFIC_HIER_TREE_SUPPORT
	if (show_message)
		log("Running hier_tree::ElaborateAll().\n");
	Array *netlists = hier_tree::ElaborateAll(&veri_libs, &vhdl_libs, parameters);
	Netlist *nl;
	int i;

	FOREACH_ARRAY_ITEM(netlists, i, nl)
		nl_todo->emplace(nl->CellBaseName(), nl);
	delete netlists;
#else
	if (parameters->Size())
		log_warning("Please note that parameters are not propagated during import.\n");
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	if (show_message)
		log("Running veri_file::ElaborateAll().\n");
	veri_file::ElaborateAll(work);
#endif
#ifdef VERIFIC_VHDL_SUPPORT
	if (show_message)
		log("Running vhdl_file::ElaborateAll().\n");
	vhdl_file::ElaborateAll(work);
#endif
	MapIter mi ;
	Verific::Cell *c ;
	MapIter it ;
	Library *l ;
	FOREACH_LIBRARY_OF_LIBSET(Libset::Global(),it,l) {
		if (l == Library::Primitives() || l == Library::Operators()) continue;
		FOREACH_CELL_OF_LIBRARY(l,mi,c) {
			MapIter ni ;
			Netlist *nl;
			FOREACH_NETLIST_OF_CELL(c, ni, nl) {
				if (nl)
					nl_todo->emplace(nl->CellBaseName(), nl);
			}
		}
	}
#endif
}

std::set<std::string> import_tops(const char* work, std::map<std::string,Netlist*> *nl_todo, Map *parameters, bool show_message, std::string ppfile YS_MAYBE_UNUSED, std::vector<std::string> &tops, std::string *top = nullptr)
{
	std::set<std::string> top_mod_names;
	Array *netlists = nullptr;
	(void)top;

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	apply_force_ram_signals(work); // SILIMATE
	verific_resolve_class_type_params(); // SILIMATE: C#(A)::x reached through C's type parameter
#endif

#ifdef VERIFIC_VHDL_SUPPORT
	VhdlLibrary *vhdl_lib = vhdl_file::GetLibrary(work, 1);
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	VeriLibrary* veri_lib = veri_file::GetLibrary(work, 1);
#endif

#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
	for (int static_elaborate = 1; static_elaborate >= 0; static_elaborate--)
#endif
	{
		Array vhdl_units;
		Array veri_modules;
		for (std::string n : tops)
		{
			const char *name = n.c_str();
			top_mod_names.insert(name);

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			VeriModule *veri_module = veri_lib ? veri_lib->GetModule(name, 1) : nullptr;
			if (veri_module) {
				if (veri_module->IsConfiguration()) {
					if (show_message)
						log("Adding Verilog configuration '%s' to elaboration queue.\n", name);
					veri_modules.InsertLast(veri_module);
					top_mod_names.erase(name);
					VeriConfiguration *cfg = (VeriConfiguration*)veri_module;
					VeriName *module_name;
					int i;
					FOREACH_ARRAY_ITEM(cfg->GetTopModuleNames(), i, module_name) {
						VeriLibrary *lib = veri_module->GetLibrary() ;
						if (module_name && module_name->IsHierName()) {
							VeriName *prefix = module_name->GetPrefix() ;
							const char *lib_name = (prefix) ? prefix->GetName() : 0 ;
							if (work != lib_name) lib = veri_file::GetLibrary(lib_name, 1) ;
						}
						if (lib && module_name)
							top_mod_names.insert(lib->GetModule(module_name->GetName(), 1)->GetName());
					}
				} else {
					if (show_message)
						log("Adding Verilog module '%s' to elaboration queue.\n", name);
					veri_modules.InsertLast(veri_module);
				}
			continue;
			}
#endif
#ifdef VERIFIC_VHDL_SUPPORT
			VhdlDesignUnit *vhdl_unit = vhdl_lib ? vhdl_lib->GetPrimUnit(name) : nullptr;
			if (vhdl_unit) {
				if (show_message)
					log("Adding VHDL unit '%s' to elaboration queue.\n", name);
				vhdl_units.InsertLast(vhdl_unit);
				if (strcmp(name, vhdl_unit->Id()->OrigName()) != 0) {
					top_mod_names.erase(name);
					top_mod_names.insert(vhdl_unit->Id()->OrigName());
					if (top && *top == name)
						*top = vhdl_unit->Id()->OrigName();
				}
				continue;
			}
#else
			(void) top; // silence warnings
#endif
			log_error("Can't find module/unit '%s'.\n", name);
		}

#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
		if (static_elaborate) {
			save_blackbox_msg_state();
			VerificExtensions::ElaborateAndRewrite(work, &veri_modules, &vhdl_units, parameters);
			verific_error_msg.clear();
			restore_blackbox_msg_state();
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			if (!ppfile.empty())
				veri_file::PrettyPrint(ppfile.c_str(), nullptr, work);
#endif
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
			continue;
		}
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		const char *lib_name = nullptr;
		SetIter si;
		FOREACH_SET_ITEM(veri_file::GetAllLOptions(), si, &lib_name) {
			VeriLibrary* veri_lib = veri_file::GetLibrary(lib_name, 0);
			if (veri_lib) {
				// Also elaborate all root modules since they may contain bind statements
				MapIter mi;
				VeriModule *veri_module;
				FOREACH_VERILOG_MODULE_IN_LIBRARY(veri_lib, mi, veri_module) {
					if (!veri_module->IsRootModule()) continue;
					veri_modules.InsertLast(veri_module);
				}
			}
		}
#endif
#ifdef VERIFIC_HIER_TREE_SUPPORT
		if (verific_promote_params_min > 0) // SILIMATE
			verific_promote_params(&veri_modules, &vhdl_units, parameters, verific_promote_params_min);
		if (show_message)
			log("Running hier_tree::Elaborate().\n");
		netlists = hier_tree::Elaborate(&veri_modules, &vhdl_units, parameters);
#else
#if defined(VERIFIC_SYSTEMVERILOG_SUPPORT) && !defined(VERIFIC_VHDL_SUPPORT)
		if (show_message)
			log("Running veri_file::ElaborateMultipleTop().\n");
		// SystemVerilog support only
		netlists = veri_file::ElaborateMultipleTop(&veri_modules, parameters);
#elif defined(VERIFIC_VHDL_SUPPORT) && !defined(VERIFIC_SYSTEMVERILOG_SUPPORT)
		if (show_message)
			log("Running vhdl_file::Elaborate().\n");
		// VHDL support	only
		netlists = new Array(top_mod_names.size());
		for (auto &name : top_mod_names) {
			vhdl_file::Elaborate(name.c_str(), work, 0, parameters);
			netlists->InsertLast(Netlist::PresentDesign());
		}
#elif defined(VERIFIC_SYSTEMVERILOG_SUPPORT) && defined(VERIFIC_VHDL_SUPPORT)
		// Both SystemVerilog and VHDL support
		if (veri_modules.Size()>0) {
			if (show_message)
				log("Running veri_file::ElaborateMultipleTop().\n");
			netlists = veri_file::ElaborateMultipleTop(&veri_modules, parameters);
		} else
			netlists = new Array(1);
		if (vhdl_units.Size()>0) {
			if (show_message)
				log("Running vhdl_file::Elaborate().\n");
			for (auto &name : top_mod_names) {
				vhdl_file::Elaborate(name.c_str(), work, 0, parameters);
				netlists->InsertLast(Netlist::PresentDesign());
			}
		}
#else
#endif
#endif
	}
	Netlist *nl;
	int i;

	FOREACH_ARRAY_ITEM(netlists, i, nl) {
		if (!nl) continue;
		if (!top_mod_names.count(nl->CellBaseName()))
			continue;
		nl->AddAtt(new Att(" \\top", NULL));
		nl_todo->emplace(nl->CellBaseName(), nl);
	}
	delete netlists;
	return top_mod_names;
}

static bool set_verific_global_flags = true;
static bool already_imported = false;

void verific_cleanup()
{
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
	VerificExtensions::Reset();
#endif
#ifdef VERIFIC_HIER_TREE_SUPPORT
	hier_tree::DeleteHierarchicalTree();
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	veri_file::Reset();
#endif
#ifdef VERIFIC_VHDL_SUPPORT
	vhdl_file::Reset();
#endif
#ifdef VERIFIC_EDIF_SUPPORT
	edif_file::Reset();
#endif
#ifdef VERIFIC_LIBERTY_SUPPORT
	synlib_file::Reset();
#endif
	Libset::Reset();
	Message::Reset();
	RuntimeFlags::DeleteAllFlags();
	set_verific_global_flags = true;
	LineFile::DeleteAllLineFiles();
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	verific_incdirs.clear();
	verific_libdirs.clear();
	verific_libexts.clear();
	verific_force_ram_signals.clear(); // SILIMATE
	verific_compile_as_blackbox.clear(); // SILIMATE
	verific_promote_params_min = 0; // SILIMATE
#endif
	verific_import_pending = false;
}

// SILIMATE: exported so direct Verific API calls get the pass's settings; reruns after verific_cleanup()
void verific_setup()
{
	if (!set_verific_global_flags)
		return;

	Message::SetConsoleOutput(0);
	Message::RegisterCallBackMsg(msg_func);

	// RuntimeFlags::SetVar("db_preserve_user_instances", 1);
	// RuntimeFlags::SetVar("db_preserve_user_nets", 1);
	// RuntimeFlags::SetVar("db_preserve_x", 1);

	RuntimeFlags::SetVar("db_allow_external_nets", 1);
	RuntimeFlags::SetVar("db_infer_wide_operators", 1);
	RuntimeFlags::SetVar("db_infer_set_reset_registers", 0);

	// Properly respect order of read and write for rams
	RuntimeFlags::SetVar("db_change_inplace_ram_blocking_write_before_read", 1);

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	RuntimeFlags::SetVar("veri_extract_dualport_rams", 0);
	// RuntimeFlags::SetVar("veri_extract_multiport_rams", 1); // SILIMATE: control this externally
	// RuntimeFlags::SetVar("veri_allow_any_ram_in_loop", 1);  // SILIMATE: control this externally
	RuntimeFlags::SetVar("veri_replace_const_exprs", 1);
	// SILIMATE: accept code other tools accept: white space after a macro's
	// continuation backslash, and checker and table as names
	RuntimeFlags::SetVar("veri_allow_whitespace_after_backslash_in_multi_line_macro", 1);
#ifdef SILIMATE_VERIFIC_EXTENSIONS
	RuntimeFlags::SetVar("veri_allow_checker_as_name", 1);
	RuntimeFlags::SetVar("veri_allow_table_as_identifier", 1);
	// takes precedence over the flag above: also a formfeed, but white space after the
	// backslash inside a string still ends the macro
	RuntimeFlags::SetVar("veri_tolerate_whitespace_after_line_continuation", 1);
#endif
#endif
#ifdef VERIFIC_VHDL_SUPPORT
	RuntimeFlags::SetVar("vhdl_extract_dualport_rams", 0);
	// RuntimeFlags::SetVar("vhdl_extract_multiport_rams", 1); // SILIMATE: control this externally
	// RuntimeFlags::SetVar("vhdl_allow_any_ram_in_loop", 1);  // SILIMATE: control this externally
	RuntimeFlags::SetVar("vhdl_replace_const_exprs", 1);

	RuntimeFlags::SetVar("vhdl_support_variable_slice", 1);
	RuntimeFlags::SetVar("vhdl_ignore_assertion_statements", 0);

	// RuntimeFlags::SetVar("vhdl_preserve_assignments", 1); // SILIMATE: control this externally
	// RuntimeFlags::SetVar("vhdl_preserve_comments", 1);    // SILIMATE: control this externally
	// RuntimeFlags::SetVar("vhdl_preserve_drivers", 1);     // SILIMATE: control this externally
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	// RuntimeFlags::SetVar("veri_preserve_assignments", 1); // SILIMATE: control this externally
	// RuntimeFlags::SetVar("veri_preserve_comments", 1);    // SILIMATE: control this externally
	// RuntimeFlags::SetVar("veri_preserve_drivers", 1);     // SILIMATE: control this externally

	// Workaround for VIPER #13851
	RuntimeFlags::SetVar("veri_create_name_for_unnamed_gen_block", 1);

	// WARNING: instantiating unknown module 'XYZ' (VERI-1063)
	Message::SetMessageType("VERI-1063", VERIFIC_ERROR);

	// Downgrade warnings about things that are normal
	// VERIFIC-WARNING [VERI-1209] foo.sv:98: expression size 7 truncated to fit in target size 6
	Message::SetMessageType("VERI-1209", VERIFIC_INFO);
	// VERIFIC-WARNING [VERI-1142] foo.sv:55: system task 'display' is ignored for synthesis
	Message::SetMessageType("VERI-1142", VERIFIC_INFO);
	// VERIFIC-WARNING [VERI-2418] foo.svh:503: parameter 'all_cfgs_gp' declared inside package 'bp_common_pkg' shall be treated as localparam
	Message::SetMessageType("VERI-2418", VERIFIC_INFO);

	// https://github.com/YosysHQ/yosys/issues/1055
	RuntimeFlags::SetVar("veri_elaborate_top_level_modules_having_interface_ports", 1) ;
#endif
	RuntimeFlags::SetVar("verific_produce_verbose_syntax_error_message", 1);

/* SILIMATE: do not warn about initial value preservation
#ifndef DB_PRESERVE_INITIAL_VALUE
#  warning Verific was built without DB_PRESERVE_INITIAL_VALUE.
#endif
*/

	set_verific_global_flags = false;
}

// SILIMATE: classify a complex portbus exactly the way Verific's Netlist::ChangePortBusStructures
// does, so struct and multi-dimensional-array ports can be split independently. Classification is
// purely by TypeRange, mirroring the stock splitter's predicate: a scalar is never split; a type
// range that is an array with a further dimension (GetNext()) is treated as an array; anything else
// (struct, union, record, or a non-array interface bundle) is treated as struct-like. Note this is
// deliberately TypeRange-based, not attribute-based: a *multi-dimensional interface array* has an
// array TypeRange and so classifies as VPB_ARRAY -- exactly as the stock splitter would treat it.
// Keeping classification identical to the stock predicate is what guarantees the split class ends
// up byte-for-byte identical to the coupled path.
enum VerificPortBusClass { VPB_OTHER = 0, VPB_STRUCT, VPB_ARRAY };

static VerificPortBusClass verific_classify_portbus(const TypeRange *tr)
{
	if (!tr)
		return VPB_OTHER;
	if (tr->IsTypeScalar())
		return VPB_OTHER;
	if (tr->IsTypeArray())
		return tr->GetNext() ? VPB_ARRAY : VPB_OTHER; // only multi-dim arrays get split
	return VPB_STRUCT; // struct / union / record / non-array interface bundle
}

// SILIMATE: the TypeRange of an array of structs (e.g. `cfg_t block_cfg_i [0:1]`) is a chain of
// array dimensions terminating in a struct, and it classifies as VPB_ARRAY because the leading
// dimension is an array. Return that terminal struct, or null when the element type is not one.
static const TypeRange *verific_array_element_struct(const TypeRange *tr)
{
	if (!tr || !tr->IsTypeArray())
		return nullptr;
	while (tr->IsTypeArray() && tr->GetNext())
		tr = tr->GetNext();
	return tr->IsTypeStructure() ? tr : nullptr;
}

// SILIMATE: re-register an array-of-struct port with its element struct collapsed into a packed
// vector, so the stock splitter (which walks this TypeRange chain to decide how deep to split)
// splits the array dimensions only and leaves each element flat: `block_cfg_i[0]` rather than
// `block_cfg_i[0].mode`. A packed struct is one vector in a VCD, so that is what keeping struct
// ports flat has to produce for these ports to resolve against a waveform. No-op when the element
// type is not a struct.
static void verific_collapse_array_element_struct(Netlist *nl, PortBus *portbus, const TypeRange *tr)
{
	const TypeRange *elem = verific_array_element_struct(tr);
	if (!elem)
		return;
	// TypeRangeStruct does not report a packed width (FullNumBits() is 1), so size the element as
	// the bus width over the number of elements spanned by the dimensions in front of the struct.
	unsigned num_elems = 1;
	std::vector<const TypeRange*> dims;
	for (const TypeRange *dim = tr; dim != elem; dim = dim->GetNext()) {
		num_elems *= unsigned(std::abs(dim->LeftRangeBound() - dim->RightRangeBound())) + 1;
		dims.push_back(dim);
	}
	unsigned total_bits = portbus->Size();
	if (num_elems == 0 || total_bits == 0 || total_bits % num_elems)
		return;

	// Rebuild the dimensions innermost-first so the copied chain ends at the packed element
	TypeRange *chain = new TypeRangeScalar(elem->GetDir(), int(total_bits / num_elems) - 1, 0, "logic");
	for (auto it = dims.rbegin(); it != dims.rend(); ++it) {
		TypeRangeArray *copy = new TypeRangeArray((*it)->GetDir(), (*it)->LeftRangeBound(),
				(*it)->RightRangeBound(), (*it)->GetTypeName(), chain);
		if ((*it)->IsPackedDimensionRange()) copy->SetPackedDimensionRange();
		if ((*it)->IsRangeSigned()) copy->SetRangeSigned();
		if ((*it)->IsUp()) copy->SetRangeUp();
		chain = copy;
	}

	// SetTypeRange refuses to overwrite, so park the original under a key that no HDL identifier
	// can collide with (Verific's leading-space convention); the netlist keeps owning it either way.
	std::string stash = std::string(" preq_elem_struct ") + portbus->Name();
	if (!nl->MoveTypeRange(portbus->Name(), stash.c_str())) {
		delete chain;
	} else if (!nl->SetTypeRange(portbus->Name(), chain)) {
		nl->MoveTypeRange(stash.c_str(), portbus->Name());
		delete chain;
	}
}

// SILIMATE: split only the requested classes of complex ports. Verific couples struct and array
// splitting under one switch (ChangePortBusStructures). To keep e.g. packed structs flat while
// still splitting unpacked arrays (matching how simulators dump VCDs), we temporarily hide the
// buses we want to keep flat across the *entire hierarchy*, run the unmodified stock hierarchical
// splitter (ChangePortBusStructures(1)) on everything that remains, then restore the hidden buses.
//
// Using the same atomic hierarchical call as the coupled (both-split) case is deliberate: the real
// splitting -- including parent-instance port-connection fixups and split-child naming -- is done
// entirely by stock Verific code, so the only difference from "split everything" is that fewer
// buses are present in the portbus maps when it runs. This avoids any per-netlist ordering concern.
//
// Hiding alone cannot express "split the array dimensions of an array of structs but not its
// element struct", since that is a single bus the splitter takes all the way down; those buses are
// instead handed to the splitter with a collapsed element TypeRange (see the helper above).
//
// Hide/restore relies on Netlist::Remove(PortBus*) being non-destructive, verified against Verific's
// implementation: Remove() only unregisters the bus from the netlist's portbus map and clears the
// bus's owner backpointer -- it does not free the PortBus and does not touch the underlying Ports or
// their PortRefs (parent-instance connections). Netlist::Add(PortBus*) requires the bus to have no
// owner (which Remove() cleared), so Remove()->Add() is the intended round-trip that leaves the bus
// grouping exactly as it was.
static void verific_selective_split_portbuses(Netlist *top, bool split_structs, bool split_arrays)
{
	if (!split_structs && !split_arrays)
		return; // keep everything flat
	if (split_structs && split_arrays) {
		top->ChangePortBusStructures(1 /* hierarchical */);
		return;
	}

	// Collect every bus to keep flat across the whole hierarchy before touching anything, so the
	// single hierarchical splitter call below sees a consistent design.
	Set netlists(POINTER_HASH);
	top->Hierarchy(netlists, 1 /* top -> bottom */);

	std::vector<std::pair<Netlist*, PortBus*>> keep_flat;
	SetIter si;
	Netlist *nl;
	FOREACH_SET_ITEM(&netlists, si, &nl) {
		if (nl->IsOperator() || nl->IsPrimitive())
			continue;
		MapIter mi;
		PortBus *portbus;
		FOREACH_PORTBUS_OF_NETLIST(nl, mi, portbus) {
			// Interface ports resolve their type via a composite name lookup (mirrors the stock splitter).
			unsigned is_intf = portbus->GetAtt(" interface_port") != 0;
			const TypeRange *tr = nl->GetTypeRange(portbus->Name(), 0 /* exhaustive */, is_intf);
			VerificPortBusClass cls = verific_classify_portbus(tr);
			if ((cls == VPB_STRUCT && !split_structs) ||
			    (cls == VPB_ARRAY && !split_arrays)) {
				keep_flat.push_back(std::make_pair(nl, portbus));
				continue;
			}
			// An array of structs is one VPB_ARRAY bus that the stock splitter would split all the
			// way down to per-field ports; collapse its element struct so only the dimensions split.
			if (cls == VPB_ARRAY && !split_structs)
				verific_collapse_array_element_struct(nl, portbus, tr);
		}
	}

	for (auto &it : keep_flat)
		it.first->Remove(it.second);
	top->ChangePortBusStructures(1 /* hierarchical, atomic -- same stock path as the coupled case */);
	for (auto &it : keep_flat)
		it.first->Add(it.second);
}

// SILIMATE: verific_import() but for the final verific_cleanup()
static std::string elaborate_and_import(Design *design, const std::map<std::string,std::string> &parameters, std::string top, const VerificImportOptions &options)
{
	verific_sva_fsm_limit = 16;

	std::map<std::string,Netlist*> nl_todo, nl_done;

	Map verific_params(STRING_HASH);
	for (const auto &i : parameters)
		verific_params.Insert(i.first.c_str(), i.second.c_str());

	std::set<std::string> top_mod_names;
	if (!options.netlists.empty()) {
		verific_error_msg.clear(); // elaboration errors were the caller's
		for (auto nl : options.netlists) {
			nl->AddAtt(new Att(" \\top", NULL)); // as import_tops() marks its tops
			nl_todo.emplace(nl->CellBaseName(), nl);
			top_mod_names.insert(nl->CellBaseName());
		}
	} else if (top.empty()) {
		import_all("work", &nl_todo, &verific_params, false, "");
	} else {
		std::vector<std::string> tops;
		tops.push_back(top);
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		veri_file::RemoveAllLOptions();
		veri_file::AddLOption("work");
#endif
		top_mod_names = import_tops("work", &nl_todo, &verific_params, false, "", tops, &top) ;
	}

#ifdef VERIFIC_UPF_SUPPORT
	if (upf_file::GetActiveScope())
		upf_file::Elaborate(top.c_str());
#endif

	if (!verific_error_msg.empty())
		log_error("%s\n", verific_error_msg);

	// SILIMATE: the legacy -no_split_complex_ports flag forces both classes flat; the finer-grained
	// -no_split_struct_ports / -no_split_array_ports flags gate each class independently.
	bool no_split_struct = verific_no_split_struct_ports || verific_no_split_complex_ports;
	bool no_split_array = verific_no_split_array_ports || verific_no_split_complex_ports;
	for (auto nl : nl_todo)
		verific_selective_split_portbuses(nl.second, !no_split_struct, !no_split_array);

	VerificExtNets worker;
	worker.route_all_refs = options.route_all_refs;
	for (auto nl : nl_todo)
		worker.run(nl.second);

	while (!nl_todo.empty()) {
		auto it = nl_todo.begin();
		Netlist *nl = it->second;

		// SILIMATE: use Verific optimizations
		if (verific_opt) {
			std::string name = sha1_if_contain_spaces(it->first);
			log("  Optimizing netlist for %s.\n", name.c_str());

			log("    Running post-elaboration for %s.\n", name.c_str());
			nl->PostElaborationProcess();
		}

		if (nl_done.count(it->first) == 0) {
			VerificImporter importer(false, false, options.nosva, options.sva_continue, false, false, false, false);
			importer.mode_blackbox_prims = options.blackbox_prims;
			nl_done[it->first] = it->second;
			// SILIMATE: an error leaves no partly imported module behind
			try {
				importer.import_netlist(design, nl, nl_todo, top_mod_names.count(nl->CellBaseName()));
			} catch (VerificImportError &e) {
				e.module = nl->CellBaseName();
				if (!options.errors) {
					if (importer.module)
						design->remove(importer.module);
					throw;
				}
				if (importer.module) {
					importer.module->makeblackbox();
					importer.module->fixup_ports();
				}
				options.errors->push_back(e);
			}
		}
		nl_todo.erase(it);
	}

	if (!verific_error_msg.empty())
		log_error("%s\n", verific_error_msg);
	return top;
}

// SILIMATE: with throw_errors, an error leaves Verific as a return would
std::string verific_import(Design *design, const std::map<std::string,std::string> &parameters, std::string top, const VerificImportOptions &options)
{
	bool throwing = options.throw_errors || options.errors;
	verific_import_throw = throwing;
	try {
		top = elaborate_and_import(design, parameters, top, options);
	} catch (...) {
		verific_import_throw = false;
		if (throwing) {
			verific_error_msg.clear();
			if (options.keep_state)
				verific_import_pending = false; // as on success, so hierarchy doesn't import again
			else
				verific_cleanup();
		}
		throw;
	}
	verific_import_throw = false;
	if (options.keep_state)
		verific_import_pending = false; // so hierarchy doesn't import again
	else
		verific_cleanup();
	return top;
}

#undef log_error
#undef log_cmd_error

YOSYS_NAMESPACE_END
#endif /* YOSYS_ENABLE_VERIFIC */

PRIVATE_NAMESPACE_BEGIN

#ifdef YOSYS_ENABLE_VERIFIC
bool check_noverific_env()
{
	const char *e = getenv("YOSYS_NOVERIFIC");
	if (e == nullptr)
		return false;
	if (atoi(e) == 0)
		return false;
	return true;
}
#endif

struct VerificPass : public Pass {
	VerificPass() : Pass("verific", "load Verilog and VHDL designs using Verific") { }

#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
	void on_register() override	{ VerificExtensions::Reset(); }
#endif

	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("    verific {-vlog95|-vlog2k|-sv2005|-sv2009|-sv2012|\n");
		log("             -sv2017|-sv2023|-sv} <verilog-file>..\n");
		log("\n");
		log("Load the specified Verilog/SystemVerilog files into Verific.\n");
		log("Note that -sv option will use latest supported SystemVerilog standard.\n");
		log("\n");
		log("All files specified in one call to this command are one compilation unit.\n");
		log("Files passed to different calls to this command are treated as belonging to\n");
		log("different compilation units.\n");
		log("\n");
		log("Additional -D<macro>[=<value>] options may be added after the option indicating\n");
		log("the language version (and before file names) to set additional verilog defines.\n");
		log("The macros YOSYS, SYNTHESIS, and VERIFIC are defined implicitly.\n");
		log("\n");
		log("\n");
		log("    verific -formal <verilog-file>..\n");
		log("\n");
		log("Like -sv, but define FORMAL instead of SYNTHESIS.\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_VHDL_SUPPORT
		log("    verific {-vhdl87|-vhdl93|-vhdl2k|-vhdl2008|-vhdl2019|-vhdl} <vhdl-file>..\n");
		log("\n");
		log("Load the specified VHDL files into Verific.\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_EDIF_SUPPORT
		log("    verific {-edif} <edif-file>..\n");
		log("\n");
		log("Load the specified EDIF files into Verific.\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_LIBERTY_SUPPORT
		log("    verific {-liberty} <liberty-file>..\n");
		log("\n");
		log("Load the specified Liberty files into Verific.\n");
		log("Default library when -work is not present is one specified in liberty file.\n");
		log("To use from SystemVerilog or VHDL use -L to specify liberty library.\n");
		log("\n");
		log("    -lib\n");
		log("        only create empty blackbox modules\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("    verific {-f|-F} [-vlog95|-vlog2k|-sv2005|-sv2009|\n");
#ifdef VERIFIC_VHDL_SUPPORT
		log("                     -vhdl87|-vhdl93|-vhdl2k|-vhdl2008|-vhdl2019|-vhdl|\n");
#endif
		log("                     -sv2012|-sv2017|-sv2023|-sv|-formal] <command-file>\n");
		log("\n");
		log("Load and execute the specified command file.\n");
		log("Override verilog parsing mode can be set.\n");
		log("The macros YOSYS, SYNTHESIS/FORMAL, and VERIFIC are defined implicitly.\n");
		log("\n");
		log("Command file parser supports following commands in file:\n");
		log("    +define+<MACRO>=<VALUE> - defines macro\n");
		log("    -u                      - upper case all identifier (makes Verilog parser\n");
		log("                              case insensitive)\n");
		log("    -v <filepath>           - register library name (file)\n");
		log("    -y <filepath>           - register library name (directory)\n");
		log("    +incdir+<filepath>      - specify include dir\n");
		log("    +libext+<filepath>      - specify library extension\n");
		log("    +liborder+<id>          - add library in ordered list\n");
		log("    +librescan              - unresolved modules will be always searched\n");
		log("                              starting with the first library specified\n");
		log("                              by -y/-v options.\n");
		log("    -f/-file <filepath>     - nested -f option\n");
		log("    -F <filepath>           - nested -F option (relative path)\n");
		log("    parse files:\n");
		log("        <filepath>\n");
		log("        +systemverilogext+<filepath>\n");
		log("        +verilog1995ext+<filepath>\n");
		log("        +verilog2001ext+<filepath>\n");
#ifdef VERIFIC_VHDL_SUPPORT
		// SILIMATE: say which files are read as VHDL
		log("    A file whose extension is .vhd, .vhdl or .vho, in any case, is read as VHDL.\n");
#endif
		log("\n");
		log("    analysis mode:\n");
		log("        -ams\n");
		log("        +v2k\n");
		log("        -sverilog\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("    verific -dump-file-closure <output.json> {-f|-F|-sv|...} <files>\n");
		log("\n");
		log("Analyze the given sources and write the complete set of consumed source files\n");
		log("(including transitively included headers) as a JSON array to <output.json>.\n");
		log("Note: -dump-file-closure must appear before the file-mode flag (-f, -F, -sv, etc.).\n");
		log("\n");
		log("\n");
		log("    verific -dump-modules <output.json>\n");
		log("\n");
		log("Write each analyzed Verilog/SystemVerilog module's source file, ports, and the\n");
		log("modules it instantiates in any generate branch to <output.json>, without\n");
		log("elaborating.\n");
		log("\n");
		log("\n");
		log("    verific [-work <libname>] -dump-ports [-chparam <name> <value>]... <output.json> <module>\n");
		log("\n");
		log("Write <module>'s port declarations to <output.json>, without elaborating. Under\n");
		log("\"ports\", each port's declaration compiles on its own: a named packed type is\n");
		log("written inline, a type parameter as its default, and every dimension as its\n");
		log("value. An enum, a class, an unpacked struct or union (or a packed one with an\n");
		log("unnamed enum member), or an interface keeps its name. Under \"declarations\",\n");
		log("the packages and interfaces declaring them are listed, each after the packages\n");
		log("it uses and the interfaces it instantiates, as their source writes them (as\n");
		log("Verific prints them where a directive or macro is).\n");
		log("A type declared in the compilation unit lists all of the unit's declarations.\n");
		log("A port must be a declaration of its own, not an expression or another name.\n");
		log("\n");
		log("  -chparam <name> <value>\n");
		log("    Evaluate the dimensions with parameter <name> set to the constant\n");
		log("    expression <value>, rather than its default. Not a localparam or a type\n");
		log("    parameter. Can be given more than once.\n");
		log("\n");
		log("\n");
#endif
		log("    verific [-work <libname>] {-sv|-vhdl|...} <hdl-file>\n");
		log("\n");
		log("Load the specified Verilog/SystemVerilog/VHDL file into the specified library.\n");
		log("(default library when -work is not present: \"work\")\n");
		log("\n");
		log("\n");
		log("    verific [-L <libname>] {-sv|-vhdl|...} <hdl-file>\n");
		log("\n");
		log("Look up external definitions in the specified library.\n");
		log("(-L may be used more than once)\n");
		log("\n");
		log("\n");
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("    verific -vlog-incdir <directory>..\n");
		log("\n");
		log("Add Verilog include directories.\n");
		log("\n");
		log("\n");
		log("    verific -vlog-libdir <directory>..\n");
		log("\n");
		log("Add Verilog library directories. Verific will search in this directories to\n");
		log("find undefined modules.\n");
		log("\n");
		log("\n");
		log("    verific -vlog-libext <extension>..\n");
		log("\n");
		log("Add Verilog library extensions, used when searching in library directories.\n");
		log("\n");
		log("\n");
		log("    verific -vlog-define <macro>[=<value>]..\n");
		log("\n");
		log("Add Verilog defines.\n");
		log("\n");
		log("\n");
		log("    verific -vlog-undef <macro>..\n");
		log("\n");
		log("Remove Verilog defines previously set with -vlog-define.\n");
		log("\n");
		log("\n");
		log("    verific -force-ram <module>.<signal>..\n");
		log("\n");
		log("Treat each listed signal as if it had a (* force_ram *) attribute in the\n");
		log("RTL, opting it into multi-port RAM extraction. The attribute is applied\n");
		log("when the design is elaborated (verific -import).\n");
		log("\n");
		log("\n");
		log("    verific -compile_as_blackbox <module>..\n");
		log("\n");
		log("Elaborate each listed module as a blackbox: keep the RTL port list\n");
		log("but skip the implementation. Unlike -ignore_module, the module is still parsed\n");
		log("\n");
		log("\n");
		log("    verific -promote_params <min_copies>\n");
		log("\n");
		log("At the next import, turn a parameter into an input port of the same name when\n");
		log("a generate loop sets it from its index and its module would otherwise\n");
		log("elaborate to at least <min_copies> copies. Each instance connects its override\n");
		log("to the port, so the module elaborates once. A parameter that sizes or selects\n");
		log("logic, sets a reset value or feeds a function stays a parameter, and so does\n");
		log("every parameter of a module whose remaining parameters would still tell more\n");
		log("than half its copies apart. Copies whose values differ in width or sign share a\n");
		log("port as wide as the widest, when every value is a non-negative number and the\n");
		log("module only assigns, connects or compares the parameter whole. A generate if\n");
		log("that tests the parameter, as in FN == 0, gets the test's outcome as a parameter\n");
		log("of its own when every instance sets the parameter to a name or literal, so the\n");
		log("module elaborates once per outcome. A module that no instance elaborates, as\n");
		log("one only in generate branches no copy takes, keeps its parameters, and passing\n");
		log("a parameter on to it doesn't keep that one.\n");
		log("\n");
		log("\n");
#endif
		log("    verific -set-error <msg_id>..\n");
		log("    verific -set-warning <msg_id>..\n");
		log("    verific -set-info <msg_id>..\n");
		log("    verific -set-ignore <msg_id>..\n");
		log("\n");
		log("Set message severity. <msg_id> is the string in square brackets when a message\n");
		log("is printed, such as VERI-1209.\n");
		log("Also errors, warnings, infos and comments could be used to set new severity for\n");
		log("all messages of certain type.\n");
		log("\n");
		log("\n");
		log("    verific -import [options] <top>..\n");
		log("\n");
		log("Elaborate the design for the specified top modules or configurations, import to\n");
		log("Yosys and reset the internal state of Verific.\n");
		log("\n");
		log("Import options:\n");
		log("\n");
		log("  -all\n");
		log("    Elaborate all modules, not just the hierarchy below the given top\n");
		log("    modules. With this option the list of modules to import is optional.\n");
		log("\n");
		log("  -gates\n");
		log("    Create a gate-level netlist.\n");
		log("\n");
		log("  -flatten\n");
		log("    Flatten the design in Verific before importing.\n");
		log("\n");
		log("  -extnets\n");
		log("    Resolve references to external nets by adding module ports as needed.\n");
		log("\n");
		log("  -no-split-complex-ports\n");
		log("    Complex ports (structs or arrays) are not split and remain packed as a single port.\n");
		log("\n");
		log("  -no-split-struct-ports\n");
		log("    Struct/record ports are not split and remain packed as a single port (arrays still split).\n");
		log("\n");
		log("  -no-split-array-ports\n");
		log("    Multi-dimensional array ports are not split and remain packed as a single port (structs still split).\n");
		log("\n");
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("  -autocover\n");
		log("    Generate automatic cover statements for all asserts\n");
		log("\n");
#endif
		log("  -fullinit\n");
		log("    Keep all register initializations, even those for non-FF registers.\n");
		log("\n");
		log("  -cells\n");
		log("    Import all cell definitions from Verific loaded libraries even if they are\n");
		log("    unused in design. Useful with \"-edif\" and \"-liberty\" option.\n");
		log("\n");
		log("  -chparam name value \n");
		log("    Elaborate the specified top modules (all modules when -all given) using\n");
		log("    this parameter value. Modules on which this parameter does not exist will\n");
		log("    cause Verific to produce a VERI-1928 or VHDL-1676 message. This option\n");
		log("    can be specified multiple times to override multiple parameters.\n");
		log("    String values must be passed in double quotes (\").\n");
		log("\n");
		log("  -v, -vv\n");
		log("    Verbose log messages. (-vv is even more verbose than -v.)\n");
		log("\n");
		log("  -pp <filename>\n");
		log("    Pretty print design after elaboration to specified file.\n");
		log("\n");
		log("The following additional import options are useful for debugging the Verific\n");
		log("bindings (for Yosys and/or Verific developers):\n");
		log("\n");
		log("  -k\n");
		log("    Keep going after an unsupported verific primitive is found. The\n");
		log("    unsupported primitive is added as blockbox module to the design.\n");
		log("    This will also add all SVA related cells to the design parallel to\n");
		log("    the checker logic inferred by it.\n");
		log("\n");
		log("  -V\n");
		log("    Import Verific netlist as-is without translating to Yosys cell types. \n");
		log("\n");
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		log("  -nosva\n");
		log("    Ignore SVA properties, do not infer checker logic.\n");
		log("\n");
		log("  -sva-continue-on-err\n");
		log("    Turns unsupported SVA from an error into a warning. Properties are imported\n");
		log("    with their trigger condition replaced with 'x and with an `unsupported_sva'\n");
		log("    attribute to produce a later error in SBY if they remain in the design.\n");
		log("\n");
		log("  -L <int>\n");
		log("    Maximum number of ctrl bits for SVA checker FSMs (default=16).\n");
		log("\n");
#endif
		log("  -n\n");
		log("    Keep all Verific names on instances and nets. By default only\n");
		log("    user-declared names are preserved.\n");
		log("\n");
		log("  -d <dump_file>\n");
		log("    Dump the Verific netlist as a verilog file.\n");
		log("\n");
		log("\n");
		log("    verific [-work <libname>] -pp [options] <filename> [<module>]..\n");
		log("\n");
		log("Pretty print design (or just module) to the specified file from the\n");
		log("specified library. (default library when -work is not present: \"work\")\n");
		log("\n");
		log("Pretty print options:\n");
		log("\n");
		log("  -verilog\n");
		log("    Save output for Verilog/SystemVerilog design modules (default).\n");
		log("\n");
		log("  -vhdl\n");
		log("    Save output for VHDL design units.\n");
		log("\n");
		log("\n");
		log("    verific -cfg [<name> [<value>]]\n");
		log("\n");
		log("Get/set Verific runtime flags.\n");
		log("\n");
		log("\n");
#if defined(YOSYS_ENABLE_VERIFIC) and defined(YOSYSHQ_VERIFIC_EXTENSIONS)
		VerificExtensions::Help();
#endif
		log("Use YosysHQ Tabby CAD Suite if you need Yosys+Verific.\n");
		log("https://www.yosyshq.com/\n");
		log("\n");
		log("Contact office@yosyshq.com for free evaluation\n");
		log("binaries of YosysHQ Tabby CAD Suite.\n");
		log("\n");
	}
#ifdef YOSYS_ENABLE_VERIFIC
	std::string frontent_rewrite(std::vector<std::string> &args, int &argidx, std::vector<std::string> &tmp_files)
	{
		std::string filename = args[argidx++];
		//Accommodate heredocs with EOT marker spaced out from "<<", e.g. "<< EOT" vs. "<<EOT"
		if (filename == "<<" && (argidx < GetSize(args))) {
			filename += args[argidx++];
		}
		if (filename.compare(0, 2, "<<") == 0) {
			if (filename.size() <= 2)
				log_error("Missing EOT marker in here document!\n");
			std::string eot_marker = filename.substr(2);
			if (Frontend::current_script_file == nullptr)
				filename = "<stdin>";
			std::string last_here_document;
			while (1) {
				std::string buffer;
				char block[4096];
				while (1) {
					if (fgets(block, 4096, Frontend::current_script_file == nullptr? stdin : Frontend::current_script_file) == nullptr)
						log_error("Unexpected end of file in here document '%s'!\n", filename);
					buffer += block;
					if (buffer.size() > 0 && (buffer[buffer.size() - 1] == '\n' || buffer[buffer.size() - 1] == '\r'))
						break;
				}
				size_t indent = buffer.find_first_not_of(" \t\r\n");
				if (indent != std::string::npos && buffer.compare(indent, eot_marker.size(), eot_marker) == 0)
					break;
				last_here_document += buffer;
			}
			filename = make_temp_file();
			tmp_files.push_back(filename);
			std::ofstream file(filename);
			file << last_here_document;
		} else {
			rewrite_filename(filename);
		}
		return filename;
	}


#ifdef VERIFIC_VHDL_SUPPORT
	void add_units_to_map(Map &map, std::string work, bool flag_lib)
	{
		MapIter mi ;
		VhdlPrimaryUnit *unit ;
		if (!flag_lib) return;
		VhdlLibrary *vhdl_lib = vhdl_file::GetLibrary(work.c_str(), 1);
		if (vhdl_lib) {
			FOREACH_VHDL_PRIMARY_UNIT(vhdl_lib, mi, unit) {
				if (!unit) continue;
				map.Insert(unit,unit);
			}
		}
		save_blackbox_msg_state();
	}

	void set_units_to_blackbox(Map &map, std::string work, bool flag_lib)
	{
		MapIter mi ;
		VhdlPrimaryUnit *unit ;
		if (!flag_lib) return;
		VhdlLibrary *vhdl_lib = vhdl_file::GetLibrary(work.c_str(), 1);
		FOREACH_VHDL_PRIMARY_UNIT(vhdl_lib, mi, unit) {
			if (!unit) continue;
			if (!map.GetValue(unit)) {
				unit->SetCompileAsBlackbox();
			}
		}
		restore_blackbox_msg_state();
	}
#endif

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	void add_modules_to_map(Map &map, std::string work, bool flag_lib)
	{
		MapIter mi ;
		VeriModule *veri_module ;
		if (!flag_lib) return;
		VeriLibrary *veri_lib = veri_file::GetLibrary(work.c_str(), 1);
		if (veri_lib) {
			FOREACH_VERILOG_MODULE_IN_LIBRARY(veri_lib, mi, veri_module) {
				if (!veri_module) continue;
				map.Insert(veri_module,veri_module);
			}
		}
		save_blackbox_msg_state();
	}

	void set_modules_to_blackbox(Map &map, std::string work, bool flag_lib)
	{
		MapIter mi ;
		VeriModule *veri_module ;
		if (!flag_lib) return;
		VeriLibrary *veri_lib = veri_file::GetLibrary(work.c_str(), 1);
		FOREACH_VERILOG_MODULE_IN_LIBRARY(veri_lib, mi, veri_module) {
			if (!veri_module) continue;
			if (!map.GetValue(veri_module)) {
				veri_module->SetCompileAsBlackbox();
			}
		}
		restore_blackbox_msg_state();
	}
#endif

	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{

		if (check_noverific_env())
			log_cmd_error("This version of Yosys is built without Verific support.\n"
					"\n"
					"Use YosysHQ Tabby CAD Suite if you need Yosys+Verific.\n"
					"https://www.yosyshq.com/\n"
					"\n"
					"Contact office@yosyshq.com for free evaluation\n"
					"binaries of YosysHQ Tabby CAD Suite.\n");

		log_header(design, "Executing VERIFIC (loading SystemVerilog and VHDL designs using Verific).\n");

		verific_setup();

		verific_verbose = 0;
		verific_sva_fsm_limit = 16;

		const char *release_str = Message::ReleaseString();
		time_t release_time = Message::ReleaseDate();
		char *release_tmstr = ctime(&release_time);
		std::vector<std::string> tmp_files;

		if (release_str == nullptr)
			release_str = "(no release string)";

		for (char *p = release_tmstr; *p; p++)
			if (*p == '\n') *p = 0;

		log("Built with Verific %s, released at %s.\n", release_str, release_tmstr);

		int argidx = 1;
		std::string work = "work";
		std::string dump_file_closure;
		bool is_work_set = false;
		(void)is_work_set;
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		veri_file::RegisterCallBackVerificStream(&verific_read_cb);
#endif
		if (GetSize(args) > argidx && (args[argidx] == "-set-error" || args[argidx] == "-set-warning" ||
				args[argidx] == "-set-info" || args[argidx] == "-set-ignore"))
		{
			msg_type_t new_type;

			if (args[argidx] == "-set-error")
				new_type = VERIFIC_ERROR;
			else if (args[argidx] == "-set-warning")
				new_type = VERIFIC_WARNING;
			else if (args[argidx] == "-set-info")
				new_type = VERIFIC_INFO;
			else if (args[argidx] == "-set-ignore")
				new_type = VERIFIC_IGNORE;
			else
				log_abort();

			for (argidx++; argidx < GetSize(args); argidx++) {
				if (Strings::compare(args[argidx].c_str(), "errors")) {
					Message::SetMessageType("VERI-1063", new_type);
					Message::SetAllMessageType(VERIFIC_ERROR, new_type);
				} else if (Strings::compare(args[argidx].c_str(), "warnings")) {
					Message::SetAllMessageType(VERIFIC_WARNING, new_type);
				} else if (Strings::compare(args[argidx].c_str(), "infos")) {
					Message::SetMessageType("VERI-1209", new_type);
					Message::SetMessageType("VERI-1142", new_type);
					Message::SetMessageType("VERI-2418", new_type);
					Message::SetAllMessageType(VERIFIC_INFO, new_type);
				} else if (Strings::compare(args[argidx].c_str(), "comments")) {
					Message::SetAllMessageType(VERIFIC_COMMENT, new_type);
				} else {
					Message::SetMessageType(args[argidx].c_str(), new_type);
				}
			}
			goto check_error;
		}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		if (GetSize(args) > argidx && args[argidx] == "-vlog-incdir") {
			for (argidx++; argidx < GetSize(args); argidx++)
				verific_incdirs.push_back(args[argidx]);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vlog-libdir") {
			for (argidx++; argidx < GetSize(args); argidx++)
				verific_libdirs.push_back(args[argidx]);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vlog-libext") {
			for (argidx++; argidx < GetSize(args); argidx++)
				verific_libexts.push_back(args[argidx]);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vlog-define") {
			for (argidx++; argidx < GetSize(args); argidx++) {
				string name = args[argidx];
				size_t equal = name.find('=');
				if (equal != std::string::npos) {
					string value = name.substr(equal+1);
					name = name.substr(0, equal);
					veri_file::DefineCmdLineMacro(name.c_str(), value.c_str());
				} else {
					veri_file::DefineCmdLineMacro(name.c_str());
				}
			}
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vlog-undef") {
			for (argidx++; argidx < GetSize(args); argidx++) {
				string name = args[argidx];
				veri_file::UndefineMacro(name.c_str());
			}
			goto check_error;
		}

		// SILIMATE: register signals that behave as if annotated with (* force_ram *) in the RTL
		if (GetSize(args) > argidx && args[argidx] == "-force-ram") {
			for (argidx++; argidx < GetSize(args); argidx++)
				verific_force_ram_signals.push_back(args[argidx]);
			goto check_error;
		}

		// SILIMATE: the analyzed modules, without elaborating them
		if (GetSize(args) > argidx && args[argidx] == "-dump-modules") {
			if (++argidx >= GetSize(args))
				log_cmd_error("Missing JSON output path for -dump-modules.\n");
			dump_verific_modules(args[argidx++].c_str());
			goto check_error;
		}

		veri_file::RemoveAllLOptions();
#endif
		for (int i = argidx; i < GetSize(args); i++)
		{
			if (args[i] == "-work" && i+1 < GetSize(args)) {
				work = args[++i];
				is_work_set = true;
				continue;
			}
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			if (args[i] == "-L" && i+1 < GetSize(args)) {
				++i;
				continue;
			}
#endif
			break;
		}
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		veri_file::AddLOption(work.c_str());
#endif
		for (int i = argidx; i < GetSize(args); i++)
		{
			if (args[i] == "-work" && i+1 < GetSize(args)) {
				++i;
				continue;
			}
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			if (args[i] == "-L" && i+1 < GetSize(args)) {
				if (args[++i] == work)
					veri_file::RemoveAllLOptions();
				continue;
			}
#endif
			break;
		}
		for (; argidx < GetSize(args); argidx++)
		{
			if (args[argidx] == "-work" && argidx+1 < GetSize(args)) {
				work = args[++argidx];
				is_work_set = true;
				continue;
			}
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			if (args[argidx] == "-L" && argidx+1 < GetSize(args)) {
				veri_file::AddLOption(args[++argidx].c_str());
				continue;
			}
#endif
			break;
		}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		if (GetSize(args) > argidx && args[argidx] == "-dump-file-closure") {
			if (++argidx >= GetSize(args))
				log_cmd_error("Missing JSON output path for -dump-file-closure.\n");
			// Must appear before -f/-F: sets dump_file_closure which is checked after ProcessFFile
			dump_file_closure = args[argidx++];
		}

		if (GetSize(args) > argidx && args[argidx] == "-optimization") {
			verific_opt = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-no_split_complex_ports") {
			verific_no_split_complex_ports = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-no_split_struct_ports") {
			verific_no_split_struct_ports = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-no_split_array_ports") {
			verific_no_split_array_ports = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-set_ignore_translate_off") {
			veri_file::SetIgnoreTranslateOff(1);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-set_relaxed_checking") {
			VeriNode::SetRelaxedChecking(1);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-set_relaxed_file_ext_modes") {
			veri_file::RemoveFileExt(".v");
			veri_file::AddFileExtMode(".v", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".vh", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".sv", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".sv1", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".svh", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".svp", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".h", veri_file::SYSTEM_VERILOG);
			veri_file::AddFileExtMode(".inc", veri_file::SYSTEM_VERILOG);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-set_relaxed_file_libext_modes") {
			veri_file::AddLibExt(".v");
			veri_file::AddLibExt(".vh");
			veri_file::AddLibExt(".sv");
			veri_file::AddLibExt(".sv1");
			veri_file::AddLibExt(".svh");
			veri_file::AddLibExt(".svp");
			veri_file::AddLibExt(".h");
			veri_file::AddLibExt(".inc");
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-promote_params") {
			if (++argidx >= GetSize(args))
				log_cmd_error("Missing minimum copy count for -promote_params.\n");
			verific_promote_params_min = atoi(args[argidx++].c_str());
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-compile_as_blackbox") {
			// Callback is invoked at library attach and first elab (VIPER #7337)
			veri_file::RegisterCompileAsBlackbox(compile_as_blackbox_cb);
			for (argidx++; argidx < GetSize(args); argidx++)
				verific_compile_as_blackbox.insert(args[argidx]);
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-ignore_module") {
			for (argidx++; argidx < GetSize(args); argidx++) {
				string name = args[argidx];
				veri_file::AddToIgnoredParsedModuleNames(name.c_str());
			}
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-unignore_module") {
			Set *ignored = veri_file::GetIgnoredModuleSet();
			for (argidx++; argidx < GetSize(args); argidx++) {
				const char *name = args[argidx].c_str();
				if (ignored)
					ignored->Remove(name);
			}
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-set_vhdl_default_library_path") {
			for (argidx++; argidx < GetSize(args); argidx++) {
#ifdef VERIFIC_VHDL_SUPPORT
				vhdl_file::SetDefaultLibraryPath(args[argidx].c_str());
#endif
			}
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-reset_autoidx") {
			autoidx = 1;
			goto check_error;
		}

#ifdef VERIFIC_UPF_SUPPORT
		if (GetSize(args) > argidx && (args[argidx] == "-upf")) {
			if (++argidx >= GetSize(args))
				log_cmd_error("Missing UPF file name.\n");
			const char *top = args[argidx].c_str();
			for (argidx++; argidx < GetSize(args); argidx++)
				upf_file::Analyze(args[argidx].c_str(), top);
			goto check_error;
		}
#endif

		if (GetSize(args) > argidx && (args[argidx] == "-f" || args[argidx] == "-F" || args[argidx] == "-FF"))
		{
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
			unsigned verilog_mode = veri_file::UNDEFINED;
#ifdef VERIFIC_VHDL_SUPPORT
			unsigned vhdl_mode = vhdl_file::UNDEFINED;
#endif
			bool is_formal = false;
#else
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			unsigned verilog_mode = veri_file::SYSTEM_VERILOG;
#endif
#ifdef VERIFIC_VHDL_SUPPORT
			unsigned vhdl_mode = vhdl_file::UNDEFINED;
#endif
#endif
			const char* filename = nullptr;

#ifdef SILIMATE_VERIFIC_EXTENSIONS
			Verific::veri_file::f_file_flags flags = (args[argidx] == "-F") ? veri_file::F_FILE_CAPITAL : (args[argidx] == "-FF" ? veri_file::F_FILE_CAPITAL_NESTED : veri_file::F_FILE_NONE);
#else
			Verific::veri_file::f_file_flags flags = (args[argidx] == "-F") ? veri_file::F_FILE_CAPITAL : veri_file::F_FILE_NONE;
#endif
			for (argidx++; argidx < GetSize(args); argidx++) {
				if (args[argidx] == "-vlog95") {
					verilog_mode = veri_file::VERILOG_95;
					continue;
				} else if (args[argidx] == "-vlog2k") {
					verilog_mode = veri_file::VERILOG_2K;
					continue;
				} else if (args[argidx] == "-sv2005") {
					verilog_mode = veri_file::SYSTEM_VERILOG_2005;
					continue;
				} else if (args[argidx] == "-sv2009") {
					verilog_mode = veri_file::SYSTEM_VERILOG_2009;
					continue;
				} else if (args[argidx] == "-sv2012") {
					verilog_mode = veri_file::SYSTEM_VERILOG_2012;
					continue;
				} else if (args[argidx] == "-sv2017") {
					verilog_mode = veri_file::SYSTEM_VERILOG_2017;
					continue;
				} else if (args[argidx] == "-sv2023") {
					verilog_mode = veri_file::SYSTEM_VERILOG_2023;
					continue;
				} else if (args[argidx] == "-sv" || args[argidx] == "-formal") {
					verilog_mode = veri_file::SYSTEM_VERILOG;
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
					if (args[argidx] == "-formal") is_formal = true;
#endif
					continue;
#ifdef VERIFIC_VHDL_SUPPORT
				// SILIMATE: only the 2008 and 2019 packages ship, so earlier dialects read the 2008 ones
				} else if (args[argidx] == "-vhdl87") {
					vhdl_mode = vhdl_file::VHDL_87;
					vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
					continue;
				} else if (args[argidx] == "-vhdl93") {
					vhdl_mode = vhdl_file::VHDL_93;
					vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
					continue;
				} else if (args[argidx] == "-vhdl2k") {
					vhdl_mode = vhdl_file::VHDL_2K;
					vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
					continue;
				} else if (args[argidx] == "-vhdl2019") {
					vhdl_mode = vhdl_file::VHDL_2019;
					vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2019").c_str());
					continue;
				} else if (args[argidx] == "-vhdl2008" || args[argidx] == "-vhdl") {
					vhdl_mode = vhdl_file::VHDL_2008;
					vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
					continue;
#endif
				} else if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}

				if (!filename) {
					filename = args[argidx].c_str();
					continue;
				} else {
					log_cmd_error("Only one filename can be specified.\n");
				}
			}
			if (!filename)
				log_cmd_error("Filename must be specified.\n");

			// SILIMATE: Add include directories, library directories, and library extensions
			for (auto &dir : verific_incdirs)
				veri_file::AddIncludeDir(dir.c_str());
			for (auto &dir : verific_libdirs)
				veri_file::AddYDir(dir.c_str());
			for (auto &ext : verific_libexts)
				veri_file::AddLibExt(ext.c_str());

			unsigned analysis_mode = verilog_mode; // keep default as provided by user if not defined in file
			Array *file_names = veri_file::ProcessFFile(filename, flags, analysis_mode);
			if (analysis_mode != verilog_mode)
				log_warning("Provided verilog mode differs from one specified in file.\n");

			/* SILIMATE: set these in define default macros
			veri_file::DefineMacro("YOSYS");
			veri_file::DefineMacro("VERIFIC");
			veri_file::DefineMacro(is_formal ? "FORMAL" : "SYNTHESIS");
			*/

#ifdef VERIFIC_VHDL_SUPPORT
			if (vhdl_mode == vhdl_file::UNDEFINED) {
				vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
				vhdl_mode = vhdl_file::VHDL_2008;
			}
			int i;
			Array *file_names_sv = new Array(POINTER_HASH);
			FOREACH_ARRAY_ITEM(file_names, i, filename) {
				std::string filename_str = filename;
				// SILIMATE: match the extension in any case, read .vho (a VHDL netlist) as VHDL,
				// and don't take a name without a dot as its own extension
				size_t dot = filename_str.find_last_of('.');
				std::string ext = dot == std::string::npos ? "" : filename_str.substr(dot + 1);
				for (auto &c : ext)
					c = tolower((unsigned char)c);
				if (ext == "vhd" || ext == "vhdl" || ext == "vho") {
					if (!vhdl_file::Analyze(filename, work.c_str(), vhdl_mode)) {
						verific_error_msg.clear();
						log_cmd_error("Reading VHDL sources failed.\n");
					}
				} else {
					file_names_sv->Insert(strdup(filename));
				}
			}
			if (!veri_file::AnalyzeMultipleFiles(file_names_sv, analysis_mode, work.c_str(), veri_file::MFCU)) {
				verific_error_msg.clear();
				log_cmd_error("Reading Verilog/SystemVerilog sources failed.\n");
			}
			delete file_names_sv;
#else
			if (!veri_file::AnalyzeMultipleFiles(file_names, analysis_mode, work.c_str(), veri_file::MFCU)) {
				verific_error_msg.clear();
				log_cmd_error("Reading Verilog/SystemVerilog sources failed.\n");
			}
#endif

			if (!dump_file_closure.empty())
				dump_verific_file_closure(dump_file_closure.c_str(), file_names);

			delete file_names;
			verific_import_pending = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && (args[argidx] == "-vlog95" || args[argidx] == "-vlog2k" || args[argidx] == "-sv2005" ||
				args[argidx] == "-sv2009" || args[argidx] == "-sv2012" || args[argidx] == "-sv2017" || args[argidx] == "-sv2023" ||
				args[argidx] == "-sv" || args[argidx] == "-formal"))
		{
			Array file_names;
			unsigned verilog_mode;

			if (args[argidx] == "-vlog95")
				verilog_mode = veri_file::VERILOG_95;
			else if (args[argidx] == "-vlog2k")
				verilog_mode = veri_file::VERILOG_2K;
			else if (args[argidx] == "-sv2005")
				verilog_mode = veri_file::SYSTEM_VERILOG_2005;
			else if (args[argidx] == "-sv2009")
				verilog_mode = veri_file::SYSTEM_VERILOG_2009;
			else if (args[argidx] == "-sv2012")
				verilog_mode = veri_file::SYSTEM_VERILOG_2012;
			else if (args[argidx] == "-sv2017")
				verilog_mode = veri_file::SYSTEM_VERILOG_2017;
			else if (args[argidx] == "-sv2023")
				verilog_mode = veri_file::SYSTEM_VERILOG_2023;
			else if (args[argidx] == "-sv" || args[argidx] == "-formal")
				verilog_mode = veri_file::SYSTEM_VERILOG;
			else
				log_abort();

			veri_file::DefineMacro("YOSYS");
			veri_file::DefineMacro("VERIFIC");
			veri_file::UndefineMacro("SYNTHESIS");
			veri_file::DefineMacro(args[argidx] == "-formal" ? "FORMAL" : "SYNTHESIS");

			for (argidx++; argidx < GetSize(args) && GetSize(args[argidx]) >= 2 && args[argidx].compare(0, 2, "-D") == 0; argidx++) {
				std::string name = args[argidx].substr(2);
				if (args[argidx] == "-D") {
					if (++argidx >= GetSize(args))
						break;
					name = args[argidx];
				}
				size_t equal = name.find('=');
				if (equal != std::string::npos) {
					string value = name.substr(equal+1);
					name = name.substr(0, equal);
					veri_file::DefineMacro(name.c_str(), value.c_str());
				} else {
					veri_file::DefineMacro(name.c_str());
				}
			}

			for (auto &dir : verific_incdirs)
				veri_file::AddIncludeDir(dir.c_str());
			for (auto &dir : verific_libdirs)
				veri_file::AddYDir(dir.c_str());
			for (auto &ext : verific_libexts)
				veri_file::AddLibExt(ext.c_str());

			bool flag_lib = false;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				file_names.Insert(strdup(filename.c_str()));
			}
			Map map(POINTER_HASH);
			add_modules_to_map(map, work, flag_lib);
			if (!veri_file::AnalyzeMultipleFiles(&file_names, verilog_mode, work.c_str(), veri_file::MFCU)) {
				verific_error_msg.clear();
				log_cmd_error("Reading Verilog/SystemVerilog sources failed.\n");
			}
			if (!dump_file_closure.empty())
				dump_verific_file_closure(dump_file_closure.c_str(), &file_names);
			char* fn;
			int i = 0;

			FOREACH_ARRAY_ITEM(&file_names, i, fn) {
				free(fn);
			}
			set_modules_to_blackbox(map, work, flag_lib);
			verific_import_pending = true;
			goto check_error;
		}
#endif

#ifdef VERIFIC_VHDL_SUPPORT
		// SILIMATE: only the 2008 and 2019 packages ship, so earlier dialects read the 2008 ones
		if (GetSize(args) > argidx && args[argidx] == "-vhdl87") {
			vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
			bool flag_lib = false;
			argidx++;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				Map map(POINTER_HASH);
				add_units_to_map(map, work, flag_lib);
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!vhdl_file::Analyze(filename.c_str(), work.c_str(), vhdl_file::VHDL_87))
					log_cmd_error("Reading `%s' in VHDL_87 mode failed.\n", filename);
				set_units_to_blackbox(map, work, flag_lib);
			}
			verific_import_pending = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vhdl93") {
			vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
			bool flag_lib = false;
			argidx++;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				Map map(POINTER_HASH);
				add_units_to_map(map, work, flag_lib);
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!vhdl_file::Analyze(filename.c_str(), work.c_str(), vhdl_file::VHDL_93))
					log_cmd_error("Reading `%s' in VHDL_93 mode failed.\n", filename);
				set_units_to_blackbox(map, work, flag_lib);
			}
			verific_import_pending = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && args[argidx] == "-vhdl2k") {
			vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
			bool flag_lib = false;
			argidx++;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				Map map(POINTER_HASH);
				add_units_to_map(map, work, flag_lib);
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!vhdl_file::Analyze(filename.c_str(), work.c_str(), vhdl_file::VHDL_2K))
					log_cmd_error("Reading `%s' in VHDL_2K mode failed.\n", filename);
				set_units_to_blackbox(map, work, flag_lib);
			}
			verific_import_pending = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && (args[argidx] == "-vhdl2019")) {
			vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2019").c_str());
			bool flag_lib = false;
			argidx++;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				Map map(POINTER_HASH);
				add_units_to_map(map, work, flag_lib);
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!vhdl_file::Analyze(filename.c_str(), work.c_str(), vhdl_file::VHDL_2019))
					log_cmd_error("Reading `%s' in VHDL_2019 mode failed.\n", filename);
				set_units_to_blackbox(map, work, flag_lib);
			}
			verific_import_pending = true;
			goto check_error;
		}

		if (GetSize(args) > argidx && (args[argidx] == "-vhdl2008" || args[argidx] == "-vhdl")) {
			vhdl_file::SetDefaultLibraryPath((proc_share_dirname() + "verific/vhdl_vdbs_2008").c_str());
			bool flag_lib = false;
			argidx++;
			while (argidx < GetSize(args)) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					argidx++;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				Map map(POINTER_HASH);
				add_units_to_map(map, work, flag_lib);
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!vhdl_file::Analyze(filename.c_str(), work.c_str(), vhdl_file::VHDL_2008))
					log_cmd_error("Reading `%s' in VHDL_2008 mode failed.\n", filename);
				set_units_to_blackbox(map, work, flag_lib);
			}
			verific_import_pending = true;
			goto check_error;
		}
#endif
#ifdef VERIFIC_EDIF_SUPPORT
		if (GetSize(args) > argidx && args[argidx] == "-edif") {
			edif_file edif;
			argidx++;
			while (argidx < GetSize(args)) {
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!edif.Read(filename.c_str()))
					log_cmd_error("Reading `%s' in EDIF mode failed.\n", filename);
			}
			goto check_error;
		}
#endif
#ifdef VERIFIC_LIBERTY_SUPPORT
		if (GetSize(args) > argidx && args[argidx] == "-liberty") {
			bool flag_lib = false;
			for (argidx++; argidx < GetSize(args); argidx++) {
				if (args[argidx] == "-lib") {
					flag_lib = true;
					continue;
				}
				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}
				break;
			}

			while (argidx < GetSize(args)) {
				std::string filename = frontent_rewrite(args, argidx, tmp_files);
				if (!synlib_file::Read(filename.c_str(), is_work_set ? work.c_str() : nullptr))
					log_cmd_error("Reading `%s' in LIBERTY mode failed.\n", filename);
				SynlibLibrary *lib = synlib_file::GetLastLibraryAnalyzed();
				if (lib && flag_lib) {
					MapIter mi ;
					Verific::Cell *c ;
					FOREACH_CELL_OF_LIBRARY(lib->GetLibrary(),mi,c) {
						MapIter ni ;
						Netlist *nl;
						FOREACH_NETLIST_OF_CELL(c, ni, nl) {
							if (nl)
								nl->MakeBlackBox();
						}
					}
				}
			}
			goto check_error;
		}
#endif
		if (argidx < GetSize(args) && args[argidx] == "-pp")
		{
			const char* filename = nullptr;
			const char* module = nullptr;
			bool mode_vhdl = false;
			for (argidx++; argidx < GetSize(args); argidx++) {
#ifdef VERIFIC_VHDL_SUPPORT
				if (args[argidx] == "-vhdl") {
					mode_vhdl = true;
					continue;
				}
#endif
				if (args[argidx] == "-verilog") {
					mode_vhdl = false;
					continue;
				}

				if (args[argidx].compare(0, 1, "-") == 0) {
					cmd_error(args, argidx, "unknown option");
					goto check_error;
				}

				if (!filename) {
					filename = args[argidx].c_str();
					continue;
				}
				if (module)
					log_cmd_error("Only one module can be specified.\n");
				module = args[argidx].c_str();
			}

			if (argidx < GetSize(args))
				cmd_error(args, argidx, "unknown option/parameter");

			if (!filename)
				log_cmd_error("Filname must be specified.\n");

			if (mode_vhdl)
#ifdef VERIFIC_VHDL_SUPPORT
				vhdl_file::PrettyPrint(filename, module, work.c_str());
#else
				goto check_error;
#endif
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			else
				veri_file::PrettyPrint(filename, module, work.c_str());
#endif
			goto check_error;
		}

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
		// SILIMATE: a module's ports, without elaborating it
		if (argidx < GetSize(args) && args[argidx] == "-dump-ports")
		{
			std::vector<std::pair<std::string, std::string>> params;
			for (argidx++; argidx+2 < GetSize(args) && args[argidx] == "-chparam"; argidx += 3)
				params.emplace_back(args[argidx+1], args[argidx+2]);
			if (argidx+2 != GetSize(args))
				log_cmd_error("-dump-ports needs an output path and a module, after any -chparam.\n");
			VeriModule *veri_module = veri_file::GetModule(args[argidx+1].c_str(), 1, work.c_str());
			if (!veri_module)
				log_cmd_error("No analyzed Verilog module '%s'.\n", args[argidx+1].c_str());
			try {
				VerificParamOverrides values;
				for (auto &param : params)
					values.set(veri_module, param.first, param.second);
				VerificPortWriter().write(veri_module, args[argidx].c_str());
			} catch (...) {
				// So the next command doesn't report this one's Verific errors
				verific_error_msg.clear();
				throw;
			}
			goto check_error;
		}
#endif

		if (GetSize(args) > argidx && args[argidx] == "-import")
		{
			std::map<std::string,Netlist*> nl_todo, nl_done;
			bool mode_all = false, mode_gates = false, mode_keep = false;
			bool mode_nosva = false, mode_sva_continue = false;
			bool mode_names = false, mode_verific = false;
			bool mode_autocover = false, mode_fullinit = false;
			bool flatten = false, extnets = false, mode_cells = false;
			// SILIMATE: seed from the sticky `verific -no_split_*_ports` globals so a flag set by an
			// earlier `verific` command is honored here too. Without this, `-import` silently
			// ignored them -- it only read its own hyphenated `-no-split-*-ports` spellings.
			bool split_struct_ports = !(verific_no_split_struct_ports || verific_no_split_complex_ports);
			bool split_array_ports = !(verific_no_split_array_ports || verific_no_split_complex_ports);
			string dumpfile;
			string ppfile;
			Map parameters(STRING_HASH);

			for (argidx++; argidx < GetSize(args); argidx++) {
				if (args[argidx] == "-all") {
					mode_all = true;
					continue;
				}
				if (args[argidx] == "-gates") {
					mode_gates = true;
					continue;
				}
				if (args[argidx] == "-flatten") {
					flatten = true;
					continue;
				}
				if (args[argidx] == "-no-split-complex-ports" || args[argidx] == "-no_split_complex_ports") {
					split_struct_ports = false;
					split_array_ports = false;
					continue;
				}
				if (args[argidx] == "-no-split-struct-ports" || args[argidx] == "-no_split_struct_ports") {
					split_struct_ports = false;
					continue;
				}
				if (args[argidx] == "-no-split-array-ports" || args[argidx] == "-no_split_array_ports") {
					split_array_ports = false;
					continue;
				}
				if (args[argidx] == "-extnets") {
					extnets = true;
					continue;
				}
				if (args[argidx] == "-k") {
					mode_keep = true;
					continue;
				}
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
				if (args[argidx] == "-nosva") {
					mode_nosva = true;
					continue;
				}
				if (args[argidx] == "-sva-continue-on-err") {
					mode_sva_continue = true;
					continue;
				}
				if (args[argidx] == "-L" && argidx+1 < GetSize(args)) {
					verific_sva_fsm_limit = atoi(args[++argidx].c_str());
					continue;
				}
				if (args[argidx] == "-autocover") {
					mode_autocover = true;
					continue;
				}
#endif
				if (args[argidx] == "-n") {
					mode_names = true;
					continue;
				}
				if (args[argidx] == "-fullinit") {
					mode_fullinit = true;
					continue;
				}
				if (args[argidx] == "-cells") {
					mode_cells = true;
					continue;
				}
				if (args[argidx] == "-chparam"  && argidx+2 < GetSize(args)) {
					const std::string &key = args[++argidx];
					const std::string &value = args[++argidx];
					unsigned new_insertion = parameters.Insert(key.c_str(), value.c_str(),
											   1 /* force_overwrite */);
					if (!new_insertion)
						log_warning_noprefix("-chparam %s already specified: overwriting.\n", key);
					continue;
				}
				if (args[argidx] == "-V") {
					mode_verific = true;
					continue;
				}
				if (args[argidx] == "-v") {
					verific_verbose = 1;
					continue;
				}
				if (args[argidx] == "-vv") {
					verific_verbose = 2;
					continue;
				}
				if (args[argidx] == "-d" && argidx+1 < GetSize(args)) {
					dumpfile = args[++argidx];
					continue;
				}
				if (args[argidx] == "-pp" && argidx+1 < GetSize(args)) {
					ppfile = args[++argidx];
					continue;
				}
				break;
			}

			if (argidx > GetSize(args) && args[argidx].compare(0, 1, "-") == 0)
				cmd_error(args, argidx, "unknown option");

			if ((unsigned long)verific_sva_fsm_limit >= sizeof(1ull)*8)
				log_cmd_error("-L %d: limit too large; maximum allowed value is %zu.\n", verific_sva_fsm_limit, sizeof(1ull)*8-1);

			if (already_imported)
				log_warning("Note that all Verific flags were reset to defaults after last -import.\n");

			std::set<std::string> top_mod_names;

			if (mode_all)
			{
				import_all(work.c_str(), &nl_todo, &parameters, true, ppfile);
			}
			else
			{
				if (argidx == GetSize(args))
					cmd_error(args, argidx, "No top module specified.\n");

				std::vector<std::string> tops;
				for (int i = argidx; i < GetSize(args); i++)
					tops.push_back(args[i].c_str());
				top_mod_names = import_tops(work.c_str(), &nl_todo, &parameters, true, ppfile, tops) ;
			}
			if (mode_cells) {
				log("Importing all cells.\n");
				Libset *gls = Libset::Global() ;
				MapIter it ;
				Library *l ;
				FOREACH_LIBRARY_OF_LIBSET(gls,it,l) {
					MapIter mi ;
					Verific::Cell *c ;
					FOREACH_CELL_OF_LIBRARY(l,mi,c) {
						if (!mode_verific && (l == Library::Primitives() || l == Library::Operators())) continue;
						MapIter ni ;
						if (c->NumOfNetlists() == 1) {
							c->GetFirstNetlist()->SetName("");
						}
						Netlist *nl;
						FOREACH_NETLIST_OF_CELL(c, ni, nl) {
							if (nl)
								nl_todo.emplace(nl->CellBaseName(), nl);
						}
					}
				}
			}

			if (!verific_error_msg.empty())
				goto check_error;

			if (flatten) {
				for (auto nl : nl_todo)
					nl.second->Flatten();
			}

			if (extnets) {
				VerificExtNets worker;
				for (auto nl : nl_todo)
					worker.run(nl.second);
			}

			for (auto nl : nl_todo)
				verific_selective_split_portbuses(nl.second, split_struct_ports, split_array_ports);

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
			if (!dumpfile.empty()) {
				VeriWrite veri_writer;
				veri_writer.WriteFile(dumpfile.c_str(), Netlist::PresentDesign());
			}
#endif
			while (!nl_todo.empty()) {
				auto it = nl_todo.begin();
				Netlist *nl = it->second;
				if (nl_done.count(it->first) == 0) {
					VerificImporter importer(mode_gates, mode_keep, mode_nosva, mode_sva_continue,
							mode_names, mode_verific, mode_autocover, mode_fullinit);
					nl_done[it->first] = it->second;
					importer.import_netlist(design, nl, nl_todo, top_mod_names.count(nl->CellBaseName()));
				}
				nl_todo.erase(it);
			}

			verific_cleanup();
			already_imported = true;
			goto check_error;
		}

		if (argidx < GetSize(args) && args[argidx] == "-cfg")
		{
			if (argidx+1 == GetSize(args)) {
				MapIter mi;
				const char *k, *s;
				unsigned long v;
				pool<std::string> lines;
				FOREACH_MAP_ITEM(RuntimeFlags::GetVarMap(), mi, &k, &v) {
					lines.insert(stringf("%s %lu", k, v));
				}
				FOREACH_MAP_ITEM(RuntimeFlags::GetStringVarMap(), mi, &k, &s) {
					if (s == nullptr)
						lines.insert(stringf("%s NULL", k));
					else
						lines.insert(stringf("%s \"%s\"", k, s));
				}
				lines.sort();
				for (auto &line : lines)
					log("verific -cfg %s\n", line);
				goto check_error;
			}

			if (argidx+2 == GetSize(args)) {
				const char *k = args[argidx+1].c_str();
				if (RuntimeFlags::HasUnsignedVar(k)) {
					log("verific -cfg %s %lu\n", k, RuntimeFlags::GetVar(k));
					goto check_error;
				}
				if (RuntimeFlags::HasStringVar(k)) {
					const char *s = RuntimeFlags::GetStringVar(k);
					if (s == nullptr)
						log("verific -cfg %s NULL\n", k);
					else
						log("verific -cfg %s \"%s\"\n", k, s);
					goto check_error;
				}
				log_cmd_error("Can't find Verific Runtime flag '%s'.\n", k);
			}

			if (argidx+3 == GetSize(args)) {
				const auto &k = args[argidx+1], &v = args[argidx+2];
				if (v == "NULL") {
					RuntimeFlags::SetStringVar(k.c_str(), nullptr);
					goto check_error;
				}
				if (v[0] == '"') {
					std::string s = v.substr(1, GetSize(v)-2);
					RuntimeFlags::SetStringVar(k.c_str(), s.c_str());
					goto check_error;
				}
				char *endptr;
				unsigned long n = strtol(v.c_str(), &endptr, 0);
				if (*endptr == 0) {
					RuntimeFlags::SetVar(k.c_str(), n);
					goto check_error;
				}
			}
		}
#ifdef YOSYSHQ_VERIFIC_EXTENSIONS
		if (VerificExtensions::Execute(args, argidx, work,
			[this](const std::vector<std::string> &args, size_t argidx, std::string msg)
				{ cmd_error(args, argidx, msg); } )) {
			goto check_error;
		}
#endif

		cmd_error(args, argidx, "Missing or unsupported mode parameter.\n");

	check_error:
		if (tmp_files.size()) {
			log("Removing temp files.\n");
			for(auto &fn : tmp_files) {
				remove(fn.c_str());
			}
		}

		if (!verific_error_msg.empty())
			log_error("%s\n", verific_error_msg);

	}
#else /* YOSYS_ENABLE_VERIFIC */
	void execute(std::vector<std::string>, RTLIL::Design *) override {
		log_cmd_error("This version of Yosys is built without Verific support.\n"
				"\n"
				"Use YosysHQ Tabby CAD Suite if you need Yosys+Verific.\n"
				"https://www.yosyshq.com/\n"
				"\n"
				"Contact office@yosyshq.com for free evaluation\n"
				"binaries of YosysHQ Tabby CAD Suite.\n");
	}
#endif
} VerificPass;

struct ReadPass : public Pass {
	ReadPass() : Pass("read", "load HDL designs") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    read {-vlog95|-vlog2k|-sv2005|-sv2009|-sv2012|\n");
		log("          -sv2017|-sv2023|-sv|-formal} <verilog-file>..\n");
		log("\n");
		log("Load the specified Verilog/SystemVerilog files. (Full SystemVerilog support\n");
		log("is only available via Verific.)\n");
		log("\n");
		log("Additional -D<macro>[=<value>] options may be added after the option indicating\n");
		log("the language version (and before file names) to set additional verilog defines.\n");
		log("\n");
		log("\n");
#ifdef VERIFIC_VHDL_SUPPORT
		log("    read {-vhdl87|-vhdl93|-vhdl2k|-vhdl2008|-vhdl2019|-vhdl} <vhdl-file>..\n");
		log("\n");
		log("Load the specified VHDL files. (Requires Verific.)\n");
		log("\n");
		log("\n");
#endif
#ifdef VERIFIC_EDIF_SUPPORT
		log("    read {-edif} <edif-file>..\n");
		log("\n");
		log("Load the specified EDIF files. (Requires Verific.)\n");
		log("\n");
		log("\n");
#endif
		log("    read {-liberty} <liberty-file>..\n");
		log("\n");
		log("Load the specified Liberty files.\n");
		log("\n");
		log("    -lib\n");
		log("        only create empty blackbox modules\n");
		log("\n");
		log("\n");
		log("    read {-f|-F} <command-file>\n");
		log("\n");
		log("Load and execute the specified command file.\n");
		log("Check verific command for more information about supported commands in file.\n");
		log("\n");
		log("\n");
		log("    read -define <macro>[=<value>]..\n");
		log("\n");
		log("Set global Verilog/SystemVerilog defines.\n");
		log("\n");
		log("\n");
		log("    read -undef <macro>..\n");
		log("\n");
		log("Unset global Verilog/SystemVerilog defines.\n");
		log("\n");
		log("\n");
		log("    read -incdir <directory>\n");
		log("\n");
		log("Add directory to global Verilog/SystemVerilog include directories.\n");
		log("\n");
		log("\n");
		log("    read -verific\n");
		log("    read -noverific\n");
		log("\n");
		log("Subsequent calls to 'read' will either use or not use Verific. Calling 'read'\n");
		log("with -verific will result in an error on Yosys binaries that are built without\n");
		log("Verific support. The default is to use Verific if it is available.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
#ifdef YOSYS_ENABLE_VERIFIC
		static bool verific_available = !check_noverific_env();
#else
		static bool verific_available = false;
#endif
		static bool use_verific = verific_available;

		if (args.size() < 2 || args[1][0] != '-')
			cmd_error(args, 1, "Missing mode parameter.\n");

		if (args[1] == "-verific" || args[1] == "-noverific") {
			if (args.size() != 2)
				cmd_error(args, 1, "Additional arguments to -verific/-noverific.\n");
			if (args[1] == "-verific") {
				if (!verific_available)
					cmd_error(args, 1, "This version of Yosys is built without Verific support.\n");
				use_verific = true;
			} else {
				use_verific = false;
			}
			return;
		}

		if (args.size() < 3)
			cmd_error(args, 3, "Missing file name parameter.\n");

		if (args[1] == "-vlog95" || args[1] == "-vlog2k") {
			if (use_verific) {
				args[0] = "verific";
			} else {
				args[0] = "read_verilog";
				args[1] = "-defer";
			}
			Pass::call(design, args);
			return;
		}

		if (args[1] == "-sv2005" || args[1] == "-sv2009" || args[1] == "-sv2012" ||
			args[1] == "-sv2017" || args[1] == "-sv2023" || args[1] == "-sv" || args[1] == "-formal") {
			if (use_verific) {
				args[0] = "verific";
			} else {
				args[0] = "read_verilog";
				if (args[1] == "-formal")
					args.insert(args.begin()+1, std::string());
				args[1] = "-sv";
				args.insert(args.begin()+1, "-defer");
			}
			Pass::call(design, args);
			return;
		}

#ifdef VERIFIC_VHDL_SUPPORT
		if (args[1] == "-vhdl87" || args[1] == "-vhdl93" || args[1] == "-vhdl2k" || args[1] == "-vhdl2008" || args[1] == "-vhdl2019" || args[1] == "-vhdl") {
			if (use_verific) {
				args[0] = "verific";
				Pass::call(design, args);
			} else {
				cmd_error(args, 1, "This version of Yosys is built without Verific support.\n");
			}
			return;
		}
#endif
#ifdef VERIFIC_EDIF_SUPPORT
		if (args[1] == "-edif") {
			if (use_verific) {
				args[0] = "verific";
				Pass::call(design, args);
			} else {
				cmd_error(args, 1, "This version of Yosys is built without Verific support.\n");
			}
			return;
		}
#endif
		if (args[1] == "-liberty") {
			if (use_verific) {
				args[0] = "verific";
			} else {
				args[0] = "read_liberty";
			}
			Pass::call(design, args);
			return;
		}
		if (args[1] == "-f" || args[1] == "-F") {
			if (use_verific) {
				args[0] = "verific";
			} else {
				args[0] = "read_verilog_file_list";
			}
			Pass::call(design, args);
			return;
		}

		if (args[1] == "-define") {
			if (use_verific) {
				args[0] = "verific";
				args[1] = "-vlog-define";
				Pass::call(design, args);
			}
			args[0] = "verilog_defines";
			args.erase(args.begin()+1, args.begin()+2);
			for (int i = 1; i < GetSize(args); i++)
				args[i] = "-D" + args[i];
			Pass::call(design, args);
			return;
		}

		if (args[1] == "-undef") {
			if (use_verific) {
				args[0] = "verific";
				args[1] = "-vlog-undef";
				Pass::call(design, args);
			}
			args[0] = "verilog_defines";
			args.erase(args.begin()+1, args.begin()+2);
			for (int i = 1; i < GetSize(args); i++)
				args[i] = "-U" + args[i];
			Pass::call(design, args);
			return;
		}

		if (args[1] == "-incdir") {
			if (use_verific) {
				args[0] = "verific";
				args[1] = "-vlog-incdir";
				Pass::call(design, args);
			}
			args[0] = "verilog_defaults";
			args[1] = "-add";
			for (int i = 2; i < GetSize(args); i++)
				args[i] = "-I" + args[i];
			Pass::call(design, args);
			return;
		}

		cmd_error(args, 1, "Missing or unsupported mode parameter.\n");
	}
} ReadPass;

PRIVATE_NAMESPACE_END
