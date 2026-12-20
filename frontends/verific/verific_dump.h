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

#ifndef VERIFIC_DUMP_H
#define VERIFIC_DUMP_H

#if defined(YOSYS_ENABLE_VERIFIC) && defined(VERIFIC_SYSTEMVERILOG_SUPPORT)

#include "kernel/yosys.h"
#include "libs/json11/json11.hpp"

#include "DataBase.h"

YOSYS_NAMESPACE_BEGIN

void dump_verific_file_closure(const char *output_path, Verific::Array *file_names);
void dump_verific_modules(const char *output_path);
void dump_verific_ports(const char *output_path, const char *module, const char *work, const std::vector<std::pair<std::string, std::string>> &params);
// the type a type parameter resolved to, or why it can't be written
json11::Json verific_type_json(const Verific::TypeRange *tr);

YOSYS_NAMESPACE_END

#endif
#endif
