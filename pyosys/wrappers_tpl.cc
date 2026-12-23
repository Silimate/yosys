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
 */

// <!-- generated includes -->
#include <pybind11/pybind11.h>
#include <pybind11/native_enum.h>
#include <pybind11/functional.h>

// duplicates for LSPs
#include "kernel/register.h"
#include "kernel/yosys_common.h"
#include "frontends/ast/ast.h" // SILIMATE

#include "pyosys/hashlib.h"
#include "pyosys/ostream.h"
#ifdef YOSYS_ENABLE_ZLIB
#include "pyosys/waveform.h"
#endif

namespace py = pybind11;

USING_YOSYS_NAMESPACE

using std::set;
using std::function;
using std::ostream;
using namespace RTLIL;

#include "wrappers.inc.cc"

namespace pyosys {
	struct Globals {};

	static bool name_renderable(const RTLIL::PooledName &n)
	{
		return n.pool() != nullptr || n.ref().empty() || ID::is_static(n.ref());
	}

	static std::string name_str(const RTLIL::PooledName &n)
	{
		if (!name_renderable(n))
			throw std::runtime_error(
				"this name has no twine pool to resolve against; render it with Design.str(name)");
		return n.str();
	}

	static std::string name_repr(const RTLIL::PooledName &n)
	{
		if (n.ref().empty())
			return "<IdString Null>";
		if (!name_renderable(n))
			return stringf("<IdString #%zu%s>", n.ref().untag().raw(), n.ref().isPublic() ? " public" : "");
		return stringf("<IdString %s>", n.str());
	}

	static py::ssize_t name_hash(const RTLIL::PooledName &n)
	{
		if (!name_renderable(n))
			return py::hash(py::int_(n.ref().raw()));
		return py::hash(py::str(n.str()));
	}

	static RTLIL::Design *owning_design(RTLIL::Design &design) { return &design; }
	static RTLIL::Design *owning_design(RTLIL::Module &module) { return module.design; }
	static RTLIL::Design *owning_design(RTLIL::Selection &selection) { return selection.current_design; } // SILIMATE
	template<typename T>
	static RTLIL::Design *owning_design(T &obj) { return obj.module ? obj.module->design : nullptr; }
	static TwinePool *twine_pool(RTLIL::Design *design) { return design ? &design->twines() : nullptr; }

	static bool lookup_constid(const std::string &text, RTLIL::IdString &out)
	{
		// SILIMATE: ID::lookup throws on a miss, which costs more than the rest of a name lookup
		bool is_public = text[0] == '\\';
		std::string_view name = std::string_view(text).substr(is_public);
		auto end = std::end(ID::static_names), it = std::lower_bound(std::begin(ID::static_names), end, name);
		if (it == end || name != *it)
			return false;
		out = RTLIL::IdString(it - std::begin(ID::static_names)).tag(is_public || text[0] != '$');
		return true;
	}

	struct PyName {
		RTLIL::PooledName name;
		std::weak_ptr<const RTLIL::Design> design;
		size_t pool_serial = 0;
		std::string text; // SILIMATE: the name outlives its design, and can be made without one

		PyName() = default;
		explicit PyName(RTLIL::IdString id) : PyName(nullptr, id) {}
		PyName(const RTLIL::Design *design, RTLIL::IdString id) : name(design, id)
		{
			if (design) {
				this->design = design->weak_from_this();
				pool_serial = design->twines().serial();
			}
			if (name_renderable(name))
				text = name.str();
		}
		explicit PyName(const std::string &text) : text(text)
		{
			RTLIL::IdString id;
			if (!text.empty() && text[0] != '\\' && text[0] != '$')
				throw py::value_error("RTLIL names must start with '\\' or '$', got '" + text + "'");
			if (lookup_constid(text, id))
				name = RTLIL::PooledName(id);
		}
	};

	static std::string py_name_str(const PyName &n) { return n.text.empty() ? name_str(n.name) : n.text; }

	static std::string design_str(RTLIL::Design &self, const PyName &n)
	{
		return n.text.empty() ? self.twines().str(n.name.ref()) : n.text;
	}

	static bool alive(const PyName &n)
	{
		if (n.name.pool() == nullptr)
			return true;
		auto design = n.design.lock();
		// SILIMATE: garbage collection may have given the id to another name
		return design && design->twines().serial() == n.pool_serial && n.name.str() == n.text;
	}

	static const RTLIL::PooledName &live(const PyName &n)
	{
		if (!alive(n))
			throw std::runtime_error("this name belongs to a design that no longer exists");
		if (n.name.empty() && !n.text.empty())
			throw std::runtime_error("the name '" + n.text + "' is in no design; get one that is from Design.id_add()");
		return n.name;
	}

	static PyName design_id_add(RTLIL::Design &self, const std::string &name)
	{
		return PyName(&self, self.twines().add(name));
	}

	struct NameArg {
		RTLIL::PooledName name;
		std::string text;
		bool is_text = false;
	};

	static RTLIL::IdString resolve_name(TwinePool *pool, const NameArg &arg, bool create)
	{
		if (!arg.is_text) {
			RTLIL::IdString ref = arg.name.ref();
			const TwinePool *src = arg.name.pool();
			if (ref.empty() || ID::is_static(ref) || src == nullptr || pool == nullptr || src == pool)
				return ref;
			return create ? pool->copy_from(*src, ref) : pool->find_from(*src, ref);
		}
		const std::string &text = arg.text;
		if (text.empty() || (text[0] != '\\' && text[0] != '$'))
			throw py::value_error("RTLIL names must start with '\\' or '$', got '" + text + "'");
		RTLIL::IdString id;
		if (lookup_constid(text, id))
			return id;
		if (pool == nullptr && !arg.name.empty())
			return arg.name.ref();
		if (pool == nullptr)
			throw py::value_error("cannot resolve name '" + text + "': the object is not part of a design");
		return create ? pool->add(text) : pool->find(text);
	}

	template<typename Owner>
	static RTLIL::IdString resolve_name(Owner &self, const NameArg &arg, bool create)
	{
		return resolve_name(twine_pool(owning_design(self)), arg, create);
	}

	template<typename Owner>
	static PyName pooled_name(Owner &self, RTLIL::IdString id)
	{
		return PyName(owning_design(self), id);
	}
}

namespace pybind11 {
namespace detail {

template <> struct type_caster<Yosys::RTLIL::PooledName> {
public:
	PYBIND11_TYPE_CASTER(Yosys::RTLIL::PooledName, const_name("IdString"));

	bool load(handle src, bool)
	{
		if (!isinstance<pyosys::PyName>(src))
			return false;
		value = pyosys::live(src.cast<const pyosys::PyName &>());
		return true;
	}
};

template <> struct type_caster<Yosys::RTLIL::IdString> {
public:
	PYBIND11_TYPE_CASTER(Yosys::RTLIL::IdString, const_name("IdString"));

	bool load(handle src, bool)
	{
		if (!src)
			return false;
		if (isinstance<pyosys::PyName>(src)) {
			value = pyosys::live(src.cast<const pyosys::PyName &>()).ref();
			return true;
		}
		if (PyUnicode_Check(src.ptr()))
			return pyosys::lookup_constid(src.cast<std::string>(), value);
		return false;
	}

	static handle cast(Yosys::RTLIL::IdString src, return_value_policy, handle)
	{
		return pybind11::cast(pyosys::PyName(src)).release();
	}
};

template <> struct type_caster<pyosys::NameArg> {
public:
	PYBIND11_TYPE_CASTER(pyosys::NameArg, const_name("IdString | str"));

	bool load(handle src, bool)
	{
		if (!src)
			return false;
		if (isinstance<pyosys::PyName>(src)) {
			// SILIMATE: by text, as the name's design may be gone
			auto &name = src.cast<const pyosys::PyName &>();
			value.text = name.text;
			value.is_text = !name.text.empty() && !Yosys::ID::is_static(name.name.ref());
			value.name = !value.is_text || pyosys::alive(name) ? name.name : Yosys::RTLIL::PooledName();
			return true;
		}
		if (PyUnicode_Check(src.ptr())) {
			value.text = src.cast<std::string>();
			value.is_text = true;
			return true;
		}
		return false;
	}
};

}
}

namespace pyosys {

	static py::object design_id_find(RTLIL::Design &self, const std::string &name)
	{
		RTLIL::IdString ref = self.twines().find(name);
		if (ref.empty())
			return py::none();
		return py::cast(PyName(&self, ref));
	}

	struct SelectedMember {
		RTLIL::AttrObject *obj;
		PyName name;
	};

	static py::list module_selected_members(RTLIL::Module &self)
	{
		py::list out;
		for (auto &member : self.selected_members())
			out.append(SelectedMember{member.obj, PyName(self.design, member.name.ref())});
		return out;
	}

	static py::list module_ports(RTLIL::Module &self)
	{
		RTLIL::Design *design = owning_design(self);
		py::list out;
		for (RTLIL::IdString port : self.ports)
			out.append(py::cast(PyName(design, port)));
		return out;
	}

	// SILIMATE: containers of names are read and written through the design too
	template<typename Owner, typename Names>
	static py::list names_out(Owner &owner, const Names &names)
	{
		py::list out;
		for (RTLIL::IdString name : names)
			out.append(pooled_name(owner, name));
		return out;
	}

	template<typename Owner>
	static std::vector<RTLIL::IdString> names_in(Owner &owner, const py::iterable &source)
	{
		std::vector<RTLIL::IdString> names;
		for (py::handle name : source)
			names.push_back(resolve_name(owner, name.cast<NameArg>(), true));
		return names;
	}

	static py::dict avail_parameters_out(RTLIL::Module &self)
	{
		py::dict out;
		for (RTLIL::IdString name : self.avail_parameters)
			out[py::cast(pooled_name(self, name))] = out.size();
		return out;
	}

	static void avail_parameters_in(RTLIL::Module &self, const py::iterable &source)
	{
		idict<RTLIL::IdString> fresh;
		for (RTLIL::IdString name : names_in(self, source))
			fresh(name);
		self.avail_parameters = std::move(fresh);
	}

	static void selected_modules_in(RTLIL::Selection &self, const py::iterable &source)
	{
		auto names = names_in(self, source);
		self.selected_modules = pool<RTLIL::IdString>(names.begin(), names.end());
	}

	static py::dict selected_members_out(RTLIL::Selection &self)
	{
		py::dict out;
		for (auto &[module, members] : self.selected_members)
			out[py::cast(pooled_name(self, module))] = py::set(names_out(self, members));
		return out;
	}

	static void selected_members_in(RTLIL::Selection &self, const py::dict &source)
	{
		dict<RTLIL::IdString, pool<RTLIL::IdString>> fresh;
		for (auto [module, members] : source) {
			auto names = names_in(self, members.cast<py::iterable>());
			fresh[resolve_name(self, module.cast<NameArg>(), true)] = pool<RTLIL::IdString>(names.begin(), names.end());
		}
		self.selected_members = std::move(fresh);
	}

	// SILIMATE: a map taken from a clone is still usable once the clone is added, which changes its design
	struct DesignRef {
		RTLIL::Module *module;
		RTLIL::Design *fixed;
		operator RTLIL::Design *() const { return module ? module->design : fixed; }
	};
	static DesignRef design_ref(RTLIL::Design &design) { return {nullptr, &design}; }
	static DesignRef design_ref(RTLIL::Module &module) { return {&module, nullptr}; }
	template<typename T>
	static DesignRef design_ref(T &obj) { return {obj.module, nullptr}; }

	template<typename Value>
	struct NameMapView {
		using Map = dict<RTLIL::IdString, Value>;
		DesignRef design;
		Map *map;

		static constexpr py::return_value_policy policy =
			std::is_pointer_v<Value> ? py::return_value_policy::reference : py::return_value_policy::copy;

		typename Map::iterator find(const NameArg &name) const { return map->find(resolve_name(twine_pool(design), name, false)); }

		typename Map::iterator at(const NameArg &name) const
		{
			auto it = find(name);
			if (it == map->end())
				throw py::key_error(name.is_text ? name.text : name_repr(name.name));
			return it;
		}

		py::list keys() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::cast(PyName(design, entry.first)));
			return out;
		}

		py::list values() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::cast(entry.second, policy));
			return out;
		}

		py::list items() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::make_tuple(PyName(design, entry.first), py::cast(entry.second, policy)));
			return out;
		}

		void assign(py::handle source)
		{
			Map fresh;
			py::object pairs = py::hasattr(source, "items") ? source.attr("items")() : py::reinterpret_borrow<py::object>(source);
			for (py::handle pair : pairs) {
				py::tuple kv = py::reinterpret_borrow<py::tuple>(pair);
				fresh[resolve_name(twine_pool(design), kv[0].cast<NameArg>(), true)] = kv[1].cast<Value>();
			}
			*map = std::move(fresh);
		}
	};

	template<typename Value>
	static void bind_name_map_view(py::module &m, const char *name, bool writable)
	{
		using View = NameMapView<Value>;
		auto cls = py::class_<View>(m, name)
			.def("__getitem__", [](const View &v, const NameArg &key) { return py::cast(v.at(key)->second, View::policy); })
			.def("get", [](const View &v, const NameArg &key, py::object fallback) {
				auto it = v.find(key);
				return it == v.map->end() ? fallback : py::cast(it->second, View::policy);
			}, py::arg("name"), py::arg("default") = py::none())
			.def("__contains__", [](const View &v, const NameArg &key) { return v.find(key) != v.map->end(); })
			.def("__contains__", [](const View &, py::object) { return false; })
			.def("__len__", [](const View &v) { return v.map->size(); })
			.def("__iter__", [](const View &v) { return py::iter(v.keys()); })
			.def("keys", &View::keys)
			.def("values", &View::values)
			.def("items", &View::items)
			.def("__repr__", [](const View &v) { return "<" + std::string(py::str(py::dict(v.items()))) + ">"; });
		if (writable)
			cls.def("__setitem__", [](View &v, const NameArg &key, const Value &value) { (*v.map)[resolve_name(twine_pool(v.design), key, true)] = value; })
				.def("__delitem__", [](View &v, const NameArg &key) { v.map->erase(v.at(key)); });
	}

	// SILIMATE: values are read from a copy, as their object may change or go; writes reach the object
	template<typename Value>
	struct NameMapCopy {
		NameMapView<Value> live;
		std::vector<std::pair<PyName, Value>> entries;

		NameMapCopy(const NameMapView<Value> &live) : live(live)
		{
			for (auto &[name, value] : *live.map)
				entries.emplace_back(PyName(live.design, name), value);
		}

		auto find(const NameArg &name)
		{
			std::string text = name.is_text ? name.text : name_str(name.name);
			return std::find_if(entries.begin(), entries.end(), [&](auto &entry) { return entry.first.text == text; });
		}

		auto at(const NameArg &name)
		{
			auto it = find(name);
			if (it == entries.end())
				throw py::key_error(name.is_text ? name.text : name_repr(name.name));
			return it;
		}

		template<typename F>
		py::list list(F pick) const
		{
			py::list out;
			for (auto &entry : entries)
				out.append(pick(entry));
			return out;
		}

		py::list keys() const { return list([](auto &entry) { return py::cast(entry.first); }); }
		py::list values() const { return list([](auto &entry) { return py::cast(entry.second); }); }
		py::list items() const { return list([](auto &entry) { return py::make_tuple(entry.first, entry.second); }); }
		py::dict as_dict() const { return py::dict(items()); }
	};

	template<typename Value>
	static void bind_name_map_copy(py::module &m, const char *name, bool writable)
	{
		using Copy = NameMapCopy<Value>;
		auto cls = py::class_<Copy>(m, name)
			.def("__getitem__", [](Copy &c, const NameArg &key) { return c.at(key)->second; })
			.def("get", [](Copy &c, const NameArg &key, py::object fallback) {
				auto it = c.find(key);
				return it == c.entries.end() ? fallback : py::cast(it->second);
			}, py::arg("name"), py::arg("default") = py::none())
			.def("__contains__", [](Copy &c, const NameArg &key) { return c.find(key) != c.entries.end(); })
			.def("__contains__", [](const Copy &, py::object) { return false; })
			.def("__len__", [](const Copy &c) { return c.entries.size(); })
			.def("__iter__", [](const Copy &c) { return py::iter(c.keys()); })
			.def("keys", &Copy::keys)
			.def("values", &Copy::values)
			.def("items", &Copy::items)
			.def("copy", &Copy::as_dict)
			.def("__eq__", [](const Copy &c, const Copy &other) { return c.as_dict().equal(other.as_dict()); }, py::is_operator())
			.def("__eq__", [](const Copy &c, const py::dict &other) { return c.as_dict().equal(other); }, py::is_operator())
			.def("__repr__", [](const Copy &c) { return "<" + std::string(py::str(c.as_dict())) + ">"; });
		if (writable)
			cls.def("__setitem__", [](Copy &c, const NameArg &key, const Value &value) {
				RTLIL::IdString id = resolve_name(twine_pool(c.live.design), key, true);
				(*c.live.map)[id] = value;
				auto it = c.find(key);
				if (it == c.entries.end())
					c.entries.emplace_back(PyName(c.live.design, id), value);
				else
					it->second = value;
			}).def("__delitem__", [](Copy &c, const NameArg &key) {
				auto it = c.at(key);
				c.live.map->erase(resolve_name(twine_pool(c.live.design), key, false));
				c.entries.erase(it);
			});
	}

	template<typename Value>
	static auto copy_values(const NameMapView<Value> &view)
	{
		if constexpr (std::is_pointer_v<Value>)
			return view;
		else
			return NameMapCopy<Value>(view);
	}

	// SILIMATE: a clone in no design has its names in a private one, kept until the clone is added.
	// Never destroyed, since the clones aren't either.
	static auto &clone_designs = *new std::map<RTLIL::Design *, std::shared_ptr<RTLIL::Design>>;

	static RTLIL::Module *clone_module(RTLIL::Module &self)
	{
		auto design = std::make_shared<RTLIL::Design>();
		RTLIL::Module *module = self.clone(design.get());
		design->modules_.erase(module->name);
		clone_designs[design.get()] = design;
		return module;
	}

	// SILIMATE: scripts copy a module with dst.add(module.clone()), so the clone's names move to dst
	static void set_module_design(RTLIL::Module *module, RTLIL::Design &self)
	{
		RTLIL::Design *src = module->design;
		if (src != &self) {
			if (src->module(module->name) == module)
				throw py::value_error("module " + src->twines().str(module->name) + " is in another design; add its clone()");

			auto moved = [&](RTLIL::IdString id) { return self.twines().copy_from(src->twines(), id); };
			auto rekey = [&](auto &map) {
				std::remove_reference_t<decltype(map)> fresh;
				for (auto it = map.rbegin(); it != map.rend(); ++it)
					fresh[moved(it->first)] = std::move(it->second);
				map = std::move(fresh);
			};

			if (auto *ast_module = dynamic_cast<AST::AstModule *>(module); ast_module && ast_module->ast)
				AST::remap_attr_names(ast_module->ast.get(), self.twines(), src->twines());
			module->name = moved(module->name);
			rekey(module->attributes);
			rekey(module->parameter_default_values);
			idict<RTLIL::IdString> avail_parameters;
			for (RTLIL::IdString param : module->avail_parameters)
				avail_parameters(moved(param));
			module->avail_parameters = std::move(avail_parameters);
			for (RTLIL::IdString &port : module->ports)
				port = moved(port);

			rekey(module->wires_);
			for (auto &[name, wire] : module->wires_) {
				wire->name = name;
				rekey(wire->attributes);
			}
			rekey(module->memories);
			for (auto &[name, memory] : module->memories) {
				memory->name = name;
				rekey(memory->attributes);
			}
			rekey(module->cells_);
			for (auto &[name, cell] : module->cells_) {
				cell->name = name;
				cell->type = moved(cell->type);
				rekey(cell->attributes);
				rekey(cell->parameters);
				rekey(cell->connections_);
			}
			rekey(module->processes);
			for (auto &[name, process] : module->processes) {
				process->name = name;
				rekey(process->attributes);
				std::vector<RTLIL::CaseRule *> cases = {&process->root_case};
				while (!cases.empty()) {
					RTLIL::CaseRule *rule = cases.back();
					cases.pop_back();
					rekey(rule->attributes);
					for (RTLIL::SwitchRule *sw : rule->switches) {
						rekey(sw->attributes);
						cases.insert(cases.end(), sw->cases.begin(), sw->cases.end());
					}
				}
				for (RTLIL::SyncRule *sync : process->syncs)
					for (auto &action : sync->mem_write_actions) {
						action.memid = moved(action.memid);
						rekey(action.attributes);
					}
			}
		}
		module->design = &self;
		if (src != &self)
			clone_designs.erase(src);
	}

	static void add_module(RTLIL::Design &self, RTLIL::Module *module)
	{
		set_module_design(module, self);
		self.add(module);
	}

	template<typename Owner, typename Value>
	static NameMapView<Value> name_view(Owner &owner, dict<RTLIL::IdString, Value> &map)
	{
		return {design_ref(owner), &map};
	}

	template<typename Owner, typename PyClass, typename Member>
	static void def_name_dict(PyClass &&cls, const char *name, Member member, bool writable)
	{
		auto getter = [member](Owner &self) { return copy_values(name_view(self, self.*member)); };
		if (writable)
			cls.def_property(name, getter, [member](Owner &self, py::object source) { name_view(self, self.*member).assign(source); });
		else
			cls.def_property_readonly(name, getter);
	}

	// Trampolines for Classes with Python-Overridable Virtual Methods
	// https://pybind11.readthedocs.io/en/stable/advanced/classes.html#overriding-virtual-functions-in-python
	class PassTrampoline : public Pass {
	public:
		using Pass::Pass;

		void help() override {
			PYBIND11_OVERRIDE(void, Pass, help);
		}

		bool formatted_help() override {
			PYBIND11_OVERRIDE(bool, Pass, formatted_help);
		}

		void clear_flags() override {
			PYBIND11_OVERRIDE(void, Pass, clear_flags);
		}

		void execute(std::vector<std::string> args, RTLIL::Design *design) override {
			PYBIND11_OVERRIDE_PURE(
				void,
				Pass,
				execute,
				args,
				design
			);
		}

		void on_register() override {
			PYBIND11_OVERRIDE(void, Pass, on_register);
		}

		void on_shutdown() override {
			PYBIND11_OVERRIDE(void, Pass, on_shutdown);
		}

		bool replace_existing_pass() const override {
			PYBIND11_OVERRIDE(
				bool,
				Pass,
				replace_existing_pass
			);
		}
	};

	class MonitorTrampoline : public RTLIL::Monitor {
	public:
		using RTLIL::Monitor::Monitor;

		void notify_module_add(RTLIL::Module *module) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_module_add,
				module
			);
		}

		void notify_module_del(RTLIL::Module *module) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_module_del,
				module
			);
		}

		void notify_connect(
			RTLIL::Cell *cell,
			RTLIL::IdString port,
			const RTLIL::SigSpec &old_sig,
			const RTLIL::SigSpec &sig
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				cell,
				port,
				old_sig,
				sig
			);
		}

		void notify_connect(
			RTLIL::Module *module,
			const RTLIL::SigSig &sigsig
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				module,
				sigsig
			);
		}

		void notify_connect(
			RTLIL::Module *module,
			const std::vector<RTLIL::SigSig> &sigsig_vec
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				module,
				sigsig_vec
			);
		}

		void notify_blackout(
			RTLIL::Module *module
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_blackout,
				module
			);
		}
	};

	// not upstreamed bec it leaks memory
	void log_to_stream(py::object o)
	{
		auto output = new py::python_ostream(o);
		Yosys::logger().clear();
		Yosys::logger().add_sink<Yosys::StreamLogSink>(*output);
	}

	PYBIND11_MODULE(libyosys, m) {
		// this code is run on import
		m.doc() = "python access to libyosys";

		if (!yosys_already_setup()) {
			logger().add_sink<ConsoleLogSink>();
			yosys_setup();

			// Cleanup
			m.add_object("_cleanup_handle", py::capsule([](){
				yosys_shutdown();
			}));
		}

#ifdef YOSYS_ENABLE_ZLIB
		bind_waveform(m);
#endif

		// Logging Methods
		m.def("log_header", [](Design *d, std::string s) { logger().formatted_header(d, "%s", s); });
		m.def("log", [](std::string s) { logger().formatted_string(LogSeverity::Info, LogSourceLocation{}, {}, "%s", s); });
		m.def("log_file_info", [](std::string file, int line, std::string s) { logger().formatted_string(LogSeverity::Info, LogSourceLocation(file,line), "Info: ", "%s", s); });
		m.def("log_warning", [](std::string s) { logger().formatted_warning(LogSourceLocation{}, "Warning: ", "%s", s); });
		m.def("log_warning_noprefix", [](std::string s) { logger().formatted_warning(LogSourceLocation{}, "", "%s", s); });
		m.def("log_file_warning", [](std::string file, int line, std::string s) { logger().formatted_warning(LogSourceLocation(file,line), "Warning: ", "%s", s); });
		m.def("log_error", [](std::string s) { logger().formatted_error(LogSourceLocation{}, "ERROR: ", "%s", s); });
		m.def("log_file_error", [](std::string file, int line, std::string s) { logger().formatted_error(LogSourceLocation(file,line), "ERROR: ", "%s", s); });
		m.def("log_to_stream", &log_to_stream);

		// Namespace to host global objects
		auto global_variables = py::class_<Globals>(m, "Globals");

		// Trampoline Classes
		py::class_<Pass, pyosys::PassTrampoline, std::unique_ptr<Pass, py::nodelete>>(m, "Pass")
			.def(py::init([](std::string name, std::string short_help) {
				auto created = new pyosys::PassTrampoline(name, short_help);
				Pass::init_register();
				return created;
			}), py::arg("name"), py::arg("short_help"))
			.def("help", &Pass::help)
			.def("formatted_help", &Pass::formatted_help)
			.def("execute", &Pass::execute)
			.def("clear_flags", &Pass::clear_flags)
			.def("on_register", &Pass::on_register)
			.def("on_shutdown", &Pass::on_shutdown)
			.def("replace_existing_pass", &Pass::replace_existing_pass)
			.def("experimental", &Pass::experimental)
			.def("internal", &Pass::internal)
			.def("pre_execute", &Pass::pre_execute)
			.def("post_execute", &Pass::post_execute)
			.def("cmd_log_args", &Pass::cmd_log_args)
			.def("cmd_error", &Pass::cmd_error)
			.def("extra_args", &Pass::extra_args)
			.def("call", py::overload_cast<RTLIL::Design *,std::string>(&Pass::call))
			.def("call", py::overload_cast<RTLIL::Design *,std::vector<std::string>>(&Pass::call))
		;

		py::class_<RTLIL::Monitor, pyosys::MonitorTrampoline>(m, "Monitor")
			.def(py::init([]() {
				return new pyosys::MonitorTrampoline();
			}))
			.def("notify_module_add", &RTLIL::Monitor::notify_module_add)
			.def("notify_module_del", &RTLIL::Monitor::notify_module_del)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Cell *,
					RTLIL::IdString,
					const RTLIL::SigSpec &,
					const RTLIL::SigSpec &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Module *,
					const RTLIL::SigSig &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Module *,
					const std::vector<RTLIL::SigSig> &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def("notify_blackout", &RTLIL::Monitor::notify_blackout)
		;

		py::class_<PyName>(m, "IdString")
			// SILIMATE
			.def(py::init<>())
			.def(py::init<const PyName &>(), py::arg("name"))
			.def(py::init<const std::string &>(), py::arg("name"))
			.def("str", &py_name_str)
			.def("c_str", &py_name_str) // SILIMATE
			.def("empty", [](const PyName &n) { return n.text.empty() && n.name.empty(); })
			.def("isPublic", [](const PyName &n) { return n.text.empty() ? n.name.isPublic() : n.text[0] == '\\'; })
			.def("__str__", &py_name_str)
			.def("__repr__", [](const PyName &n) { return n.text.empty() ? name_repr(n.name) : "<IdString " + n.text + ">"; })
			.def("__hash__", [](const PyName &n) { return n.text.empty() ? name_hash(n.name) : py::hash(py::str(n.text)); })
			.def("__eq__", [](const PyName &n, const NameArg &rhs) { return py_name_str(n) == (rhs.is_text ? rhs.text : name_str(rhs.name)); })
			.def("__lt__", [](const PyName &a, const PyName &b) { return py_name_str(a) < py_name_str(b); })
		;

		// Bind Opaque Containers
		bind_autogenerated_opaque_containers(m);

		// <!-- generated pymod-level code -->

		bind_name_map_copy<RTLIL::Const>(m, "NameConstView", true);
		bind_name_map_copy<RTLIL::SigSpec>(m, "NameSigSpecView", false);
		bind_name_map_view<RTLIL::Module *>(m, "NameModuleView", false);
		bind_name_map_view<RTLIL::Wire *>(m, "NameWireView", false);
		bind_name_map_view<RTLIL::Cell *>(m, "NameCellView", false);
		bind_name_map_view<RTLIL::Memory *>(m, "NameMemoryView", false);
		bind_name_map_view<RTLIL::Process *>(m, "NameProcessView", false);

		auto design_cls = py::reinterpret_borrow<py::class_<RTLIL::Design, std::shared_ptr<RTLIL::Design>>>(m.attr("Design"));
		design_cls.def("add", &add_module, py::arg("module")); // SILIMATE
		def_name_dict<RTLIL::Design>(design_cls, "modules_", &RTLIL::Design::modules_, false);
		design_cls
			.def("id_add", &design_id_add, py::arg("name"))
			.def("id_find", &design_id_find, py::arg("name"))
			.def("str", &design_str, py::arg("name"));

		auto module_cls = py::reinterpret_borrow<py::class_<RTLIL::Module>>(m.attr("Module"));
		def_name_dict<RTLIL::Module>(module_cls, "attributes", &RTLIL::Module::attributes, true);
		def_name_dict<RTLIL::Module>(module_cls, "wires_", &RTLIL::Module::wires_, false);
		def_name_dict<RTLIL::Module>(module_cls, "cells_", &RTLIL::Module::cells_, false);
		def_name_dict<RTLIL::Module>(module_cls, "memories", &RTLIL::Module::memories, false);
		def_name_dict<RTLIL::Module>(module_cls, "processes", &RTLIL::Module::processes, false);
		def_name_dict<RTLIL::Module>(module_cls, "parameter_default_values", &RTLIL::Module::parameter_default_values, true);
		module_cls.def_property_readonly("ports", &module_ports);
		// SILIMATE
		module_cls.def_property("avail_parameters", &avail_parameters_out, &avail_parameters_in);
		module_cls.def_property("design", [](RTLIL::Module &self) { return self.design; }, &set_module_design,
			py::return_value_policy::reference_internal);
		module_cls.def("clone", &clone_module, py::return_value_policy::reference, py::prepend());
		py::reinterpret_borrow<py::class_<RTLIL::Selection>>(m.attr("Selection"))
			.def_property("selected_modules",
				[](RTLIL::Selection &self) { return py::set(names_out(self, self.selected_modules)); }, &selected_modules_in)
			.def_property("selected_members", &selected_members_out, &selected_members_in);
		py::class_<SelectedMember>(m, "SelectedMember")
			.def_readonly("obj", &SelectedMember::obj)
			.def_readonly("name", &SelectedMember::name);
		module_cls.def("selected_members", &module_selected_members);

		auto cell_cls = py::reinterpret_borrow<py::class_<RTLIL::Cell>>(m.attr("Cell"));
		def_name_dict<RTLIL::Cell>(cell_cls, "attributes", &RTLIL::Cell::attributes, true);
		def_name_dict<RTLIL::Cell>(cell_cls, "parameters", &RTLIL::Cell::parameters, true);
		def_name_dict<RTLIL::Cell>(cell_cls, "connections_", &RTLIL::Cell::connections_, false);
		cell_cls.def("connections", [](RTLIL::Cell &self) { return copy_values(name_view(self, self.connections_)); }); // SILIMATE

		def_name_dict<RTLIL::Wire>(py::reinterpret_borrow<py::class_<RTLIL::Wire>>(m.attr("Wire")), "attributes", &RTLIL::Wire::attributes, true);
		def_name_dict<RTLIL::Memory>(py::reinterpret_borrow<py::class_<RTLIL::Memory>>(m.attr("Memory")), "attributes", &RTLIL::Memory::attributes, true);
		def_name_dict<RTLIL::Process>(py::reinterpret_borrow<py::class_<RTLIL::Process>>(m.attr("Process")), "attributes", &RTLIL::Process::attributes, true);
	};
};
