// Python bindings for waveform declarations and chronological FSDB changes.
#pragma once
#include "kernel/fstdata.h"

inline void bind_waveform(pybind11::module_ &m)
{
	namespace py = pybind11;
	using namespace Yosys;
	WaveformStream::resolve_reader = [] {
		py::gil_scoped_acquire gil;
		auto providers = py::module_::import("importlib.metadata").attr("entry_points")(
			py::arg("group") = "yosys.waveform_readers", py::arg("name") = "fsdb");
		for (auto provider : providers) {
			auto command = provider.attr("load")()();
			std::vector<std::string> argv;
			for (auto item : command) argv.push_back(py::cast<std::string>(item));
			return argv;
		}
		return WaveformStream::Command{};
	};
	py::class_<FstVar>(m, "WaveformVar")
		.def_readonly("id", &FstVar::id)
		.def_readonly("scope", &FstVar::scope)
		.def_readonly("name", &FstVar::name)
		.def_readonly("width", &FstVar::width);
	// Iterates over the index in place: a list of a large recording's signals would double its memory
	py::class_<FstData>(m, "Waveform")
		.def(py::init<std::string>())
		.def_property_readonly("scale", &FstData::getScale, "Power of ten of one tick in seconds.")
		.def_property_readonly("start", &FstData::getStartTime)
		.def_property_readonly("end", &FstData::getEndTime)
		.def("__iter__", [](const FstData &self) {
			return py::make_iterator(self.getVars().begin(), self.getVars().end());
		}, py::keep_alive<0, 1>());
	py::class_<WaveformStream>(m, "FsdbChanges")
		.def(py::init([](const std::string &file, py::iterable ids, uint64_t end) {
			std::vector<uint32_t> handles;
			for (auto id : ids) handles.push_back(py::cast<uint32_t>(id));
			return std::make_unique<WaveformStream>(WaveformStream::Command{"--changes", file, std::to_string(end)}, handles);
		}))
		.def("__iter__", [](WaveformStream &self) -> WaveformStream & { return self; }, py::return_value_policy::reference_internal)
		.def("__next__", [](WaveformStream &self) {
			uint64_t time;
			uint32_t handle;
			std::string value;
			if (!self.change(time, handle, value)) throw py::stop_iteration();
			return py::make_tuple(time, handle, value);
		});
}
