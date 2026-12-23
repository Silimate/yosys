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

// SILIMATE: the verific command's -dump-file-closure, -dump-modules and -dump-ports

#include "kernel/yosys.h"
#include "kernel/json.h"

#if defined(YOSYS_ENABLE_VERIFIC) && defined(VERIFIC_SYSTEMVERILOG_SUPPORT)

#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Woverloaded-virtual"
#endif

#include "Array.h"
#include "FileSystem.h"
#include "Strings.h"
#include "VeriBaseValue_Stat.h"
#include "VeriExpression.h"
#include "VeriId.h"
#include "VeriLibrary.h"
#include "VeriModule.h"
#include "VeriModuleItem.h"
#include "VeriScope.h"
#include "VeriVisitor.h"
#include "veri_file.h"

#ifdef __clang__
#pragma clang diagnostic pop
#endif

#include "frontends/verific/verific.h"
#include "frontends/verific/verific_dump.h"

#ifdef VERIFIC_NAMESPACE
using namespace Verific;
#endif

YOSYS_NAMESPACE_BEGIN

void dump_verific_file_closure(const char *output_path, Array *file_names)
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
void dump_verific_modules(const char *output_path)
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

Json verific_type_json(const TypeRange *tr)
{
	return VerificTypeWriter().write(tr);
}

// SILIMATE: a module's ports, without elaborating it
void dump_verific_ports(const char *output_path, const char *module, const char *work, const std::vector<std::pair<std::string, std::string>> &params)
{
	VeriModule *veri_module = veri_file::GetModule(module, 1, work);
	if (!veri_module)
		log_cmd_error("No analyzed Verilog module '%s'.\n", module);
	try {
		VerificParamOverrides values;
		for (auto &param : params)
			values.set(veri_module, param.first, param.second);
		VerificPortWriter().write(veri_module, output_path);
	} catch (...) {
		// So the next command doesn't report this one's Verific errors
		verific_error_msg.clear();
		throw;
	}
}

YOSYS_NAMESPACE_END

#endif
