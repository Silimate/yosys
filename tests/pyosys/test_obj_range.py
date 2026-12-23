from pathlib import Path

from pyosys import libyosys as ys

__file_dir__ = Path(__file__).absolute().parent

d = ys.Design()
ys.run_pass(f"read_verilog {__file_dir__ / 'spm.cut.v.gz'}", d)
ys.run_pass("hierarchy -auto-top", d)

# the ranges over a design's and a module's objects come as lists
assert d.top_module() in list(d.modules())
m = d.top_module()
assert len(m.wires()) == len(m.wires_) > 0
assert len(m.cells()) == len(m.cells_) > 0
assert m.cells()[0].name.str() in {c.name.str() for c in m.cells()}
# a copy, so objects can be removed while walking it
for cell in m.cells():
	m.remove(cell)
assert not m.cells()
