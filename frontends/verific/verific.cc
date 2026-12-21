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
#include "kernel/log.h"
#include <stdlib.h>
#include <string.h>

#include "frontends/verific/verific.h"
#include "frontends/verific/verific_command.h"

USING_YOSYS_NAMESPACE

#ifdef YOSYS_ENABLE_VERIFIC

#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Woverloaded-virtual"
#endif

#include "Array.h"
#include "RuntimeFlags.h"
#ifdef VERIFIC_HIER_TREE_SUPPORT
#include "hier_tree.h"
#endif

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
#include "veri_file.h"
#include "VeriModule.h"
#include "VeriId.h"
#include "VeriScope.h"
#include "VeriLibrary.h"
#include "VeriExpression.h"
#endif

#ifdef VERIFIC_VHDL_SUPPORT
#include "vhdl_file.h"
#include "VhdlIdDef.h"
#include "VhdlUnits.h"
#endif

#ifdef VERIFIC_EDIF_SUPPORT
#include "edif_file.h"
#endif

#ifdef VERIFIC_LIBERTY_SUPPORT
#include "synlib_file.h"
#endif

#ifdef VERIFIC_UPF_SUPPORT
#include "upf_file.h"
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

// SILIMATE: the importer's errors throw under verific_import()'s throw_errors (verific.h)
#define log_error verific_import_error
#define log_cmd_error verific_import_cmd_error

// Verific use internally static data structures to keep current
// state, we can not mix new design with existing until current
// design is imported

void VerificSession::begin(Design *design)
{
	std::unique_lock<std::mutex> lock(mutex);
	// SILIMATE: designs share the session within a thread, as before it existed; waiting there never ends
	while (owner != nullptr && owner_thread != std::this_thread::get_id())
		cv.wait(lock);
	owner = design;
	owner_thread = std::this_thread::get_id();
}

std::unique_ptr<VerificSession> VerificSession::deferred_end(Design *)
{
	std::lock_guard<std::mutex> lock(mutex);
	if (owner == nullptr || owner_thread != std::this_thread::get_id()) // SILIMATE: any design of the thread, as before the lock
		return nullptr;
	return std::make_unique<VerificSession>();
}

VerificSession::~VerificSession()
{
	verific_cleanup();
}

// SILIMATE: part of verific_cleanup(), so direct callers of verific_import() end the session too
void VerificSession::release()
{
	std::lock_guard<std::mutex> lock(mutex);
	owner = nullptr;
	cv.notify_all();
}

int verific_verbose;
bool verific_import_pending;
string verific_error_msg;
int verific_sva_fsm_limit;
bool verific_opt; // SILIMATE: enable Verific optimizations
bool verific_no_split_complex_ports; // SILIMATE: disable splitting of all complex ports (structs + arrays)
bool verific_no_split_struct_ports; // SILIMATE: keep struct/record ports flat
bool verific_no_split_array_ports; // SILIMATE: keep multi-dimensional array ports flat
bool verific_import_throw; // SILIMATE
// SILIMATE: module names to elaborate as blackboxes (keep ports, skip body)
pool<std::string> verific_compile_as_blackbox;

#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
// SILIMATE: "<module>.<signal>" entries to treat as if annotated with (* force_ram *)
vector<string> verific_force_ram_signals;

int verific_promote_params_min; // SILIMATE: see param_ports.cc
int verific_promote_params(const Array *veri_modules, const Array *vhdl_units, const Map *parameters, int min_variants);
int verific_resolve_class_type_params(); // SILIMATE: see class_type_params.cc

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

std::set<std::string> import_tops(const char* work, std::map<std::string,Netlist*> *nl_todo, Map *parameters, bool show_message, std::string ppfile YS_MAYBE_UNUSED, std::vector<std::string> &tops, std::string *top)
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

static void set_global_flags()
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

// SILIMATE: exported so direct Verific API calls get the pass's settings; reruns after verific_cleanup()
void verific_setup()
{
	set_global_flags();
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
	veri_file::RegisterCallBackVerificStream(&verific_read_cb);
#endif
}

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
	VerificCommand::reset_settings();
	verific_import_pending = false;
	VerificSession::release();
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
void verific_selective_split_portbuses(Netlist *top, bool split_structs, bool split_arrays)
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

	verific_extnets(nl_todo, options.route_all_refs);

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

bool check_noverific_env()
{
	const char *e = getenv("YOSYS_NOVERIFIC");
	if (e == nullptr)
		return false;
	if (atoi(e) == 0)
		return false;
	return true;
}

YOSYS_NAMESPACE_END
#endif /* YOSYS_ENABLE_VERIFIC */
