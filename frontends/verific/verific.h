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

#ifndef VERIFIC_H
#define VERIFIC_H

#ifdef YOSYS_ENABLE_VERIFIC

#include <condition_variable>
#include <mutex>
#include <thread>

#include "DataBase.h"

#include "frontends/verific/verific_clocking.h"
#include "frontends/verific/verific_importer.h"

YOSYS_NAMESPACE_BEGIN

extern int verific_verbose;
extern bool verific_opt; // SILIMATE: enable Verific optimizations
extern bool verific_no_split_complex_ports; // SILIMATE: disable splitting of all complex ports (structs + arrays)
extern bool verific_no_split_struct_ports; // SILIMATE: keep struct/record ports flat
extern bool verific_no_split_array_ports; // SILIMATE: keep multi-dimensional array ports flat

struct VerificImportError;

// SILIMATE: options for direct callers of verific_import(); the defaults are the verific pass's
struct VerificImportOptions {
	bool keep_state = false; // skip the final verific_cleanup(), leaving Verific's state to the caller
	bool throw_errors = false; // an importer error throws VerificImportError instead of ending the process
	bool nosva = false; // ignore SVA properties, as the verific pass's -nosva does
	// import these elaborated top netlists and what they instantiate, instead of elaborating
	std::vector<Verific::Netlist*> netlists;
	// implies throw_errors: a module whose import fails is left as a black box with its ports, its
	// error is appended here, and the import goes on with the next module
	std::vector<VerificImportError> *errors = nullptr;
	// import an unsupported primitive, such as a switch-level tran or nmos, as an opaque $verific$
	// cell, as the verific pass's -k does, instead of failing
	bool blackbox_prims = false;
	// VerificExtNets also routes the hierarchical references it would cut: those from a module
	// instantiated more than once, through every instance, and those where a port is the
	// referenced net itself
	bool route_all_refs = false;
	// an SVA property the importer can't read is imported as an unconstrained $assert, $assume or
	// $cover cell marked unsupported_sva, as the verific pass's -sva-continue-on-err does, instead
	// of failing the module
	bool sva_continue = false;
	// connect an instance's output to its net even if nothing drives it in the instance's module,
	// as a caller that elaborates modules without their bodies needs. It applies to every module, so
	// that caller's import connects as one with the bodies does, though a modport output its module
	// leaves undriven then counts as a driver of the interface's net.
	bool connect_undriven = false;
};

// SILIMATE: an importer error under VerificImportOptions::throw_errors. The module it interrupted is
// removed from the design first (made a black box under errors), and Verific is reset unless
// keep_state is set.
struct VerificImportError : std::runtime_error {
	std::string module; // the HDL name of the module being imported, empty if none
	VerificImportError(const std::string &msg) : std::runtime_error(msg.substr(0, msg.find_last_not_of('\n') + 1)) { }
};

bool check_noverific_env();
void verific_setup();
void verific_cleanup(); // SILIMATE: the reset verific_import() ends with, for keep_state callers

struct VerificSession {
	~VerificSession();
	static void begin(Design *design);
	static std::unique_ptr<VerificSession> deferred_end(Design *design);
	static void release(); // SILIMATE
private:
	static inline std::mutex mutex;
	static inline std::condition_variable cv;
	static inline Design *owner = nullptr;
	static inline std::thread::id owner_thread; // SILIMATE
};

extern bool verific_import_pending;
extern std::string verific_import(Design *design, const std::map<std::string,std::string> &parameters, std::string top = std::string(), const VerificImportOptions &options = {});

// SILIMATE: verific.cc and verificsva.cc route the importer's log_error() and log_cmd_error() here,
// which throw instead while verific_import() runs with throw_errors
extern bool verific_import_throw;
template <typename... Args>
[[noreturn]] void verific_import_error(FmtString<TypeIdentity<Args>...> fmt, const Args &... args)
{
	if (verific_import_throw)
		throw VerificImportError(fmt.format(args...));
	log_error(fmt, args...);
}
template <typename... Args>
[[noreturn]] void verific_import_cmd_error(FmtString<TypeIdentity<Args>...> fmt, const Args &... args)
{
	if (verific_import_throw)
		throw VerificImportError(fmt.format(args...));
	log_cmd_error(fmt, args...);
}

extern pool<int> verific_sva_prims;

void verific_import_sva_assert(VerificImporter *importer, Verific::Instance *inst);
void verific_import_sva_assume(VerificImporter *importer, Verific::Instance *inst);
void verific_import_sva_cover(VerificImporter *importer, Verific::Instance *inst);
void verific_import_sva_trigger(VerificImporter *importer, Verific::Instance *inst);
bool verific_is_sva_net(VerificImporter *importer, Verific::Net *net);

extern int verific_sva_fsm_limit;

extern std::string verific_error_msg;

std::string get_full_netlist_name(Verific::Netlist *nl);
std::string sha1_if_contain_spaces(std::string str);
void save_blackbox_msg_state();
void restore_blackbox_msg_state();
void import_all(const char* work, std::map<std::string,Verific::Netlist*> *nl_todo, Verific::Map *parameters, bool show_message, std::string ppfile);
std::set<std::string> import_tops(const char* work, std::map<std::string,Verific::Netlist*> *nl_todo, Verific::Map *parameters, bool show_message, std::string ppfile, std::vector<std::string> &tops, std::string *top = nullptr);
void verific_extnets(const std::map<std::string,Verific::Netlist*> &nl_todo, bool route_all_refs = false);
// SILIMATE: ChangePortBusStructures() on top and what it instantiates, for struct and array ports separately
void verific_selective_split_portbuses(Verific::Netlist *top, bool split_structs, bool split_arrays);
extern pool<std::string> verific_compile_as_blackbox;
#ifdef VERIFIC_SYSTEMVERILOG_SUPPORT
extern std::vector<std::string> verific_force_ram_signals;
extern int verific_promote_params_min;
#endif

YOSYS_NAMESPACE_END

#endif
#endif
