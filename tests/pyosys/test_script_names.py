# SILIMATE: what scripts rely on to build names, keep them and move them between designs
import tempfile
from pathlib import Path

from pyosys import libyosys as ys

Id, Const = ys.IdString, ys.Const

def raises(error, call):
	try:
		call()
	except error:
		return True
	return False

d = ys.Design()
m = d.addModule(Id("\\top"))
w = m.addWire(Id("\\data"), 4)
c = m.addCell(Id("\\u_child"), Id("\\child"))
c.setPort(Id("\\custom"), ys.SigSpec(w))
c.setPort(Id("\\A"), ys.SigSpec(w))
c.setParam(Id("\\DEPTH"), Const(4, 32))

# a name built from text works wherever one read from a design does
assert Id("\\data") == w.name == "\\data" and hash(Id("\\data")) == hash(w.name)
assert Id("\\data") != Id("\\other") and Id("\\a") < Id("\\b")
assert str(Id("$and")) == Id("$and").c_str() == "$and" and not Id("$and").isPublic() and Id("\\A").isPublic()
assert d.module(Id("\\top")).wire(Id("\\data")).name == w.name
assert m.wire(Id("\\missing")) is None
assert Id("\\DEPTH") in c.parameters and c.hasPort(Id("\\custom"))
assert raises(ValueError, lambda: Id("no_prefix"))
assert Id(w.name) == w.name == Id(Id("\\data")) and Id().empty() and not Id(w.name).empty()

# parameters and connections are read as copies, so they can outlast their cell
saved, conns = c.parameters, c.connections()
c.parameters = {}
assert not c.hasParam("\\DEPTH") and saved["\\DEPTH"] == Const(4, 32)
m.remove(c)
other = m.addCell("\\u_other", "\\child")
other.setPort("\\A", ys.SigSpec(w))
assert other.connections() != conns
other.setPort("\\custom", ys.SigSpec(w))
assert other.connections() == conns == conns.copy() and other.connections() is not conns
assert {str(port): sig for port, sig in conns.items()} == {"\\custom": ys.SigSpec(w), "\\A": ys.SigSpec(w)}
c = m.addCell("\\u_child", "\\child")
c.parameters = saved
assert c.getParam("\\DEPTH") == Const(4, 32)
# writing to one changes the cell too
held = c.parameters
held["\\WIDTH"] = Const(8, 32)
assert c.getParam("\\WIDTH") == held["\\WIDTH"] == Const(8, 32)
del held["\\DEPTH"]
assert not c.hasParam("\\DEPTH") and "\\DEPTH" not in held and len(held) == 1

m.avail_parameters = [Id("\\P"), "\\Q"]
assert sorted(map(str, m.avail_parameters)) == sorted(map(str, m.avail_parameters.keys())) == ["\\P", "\\Q"]
assert m.avail_parameters == {"\\P": 0, "\\Q": 1}

sel = ys.Selection(False, False, d)
sel.selected_modules = {Id("\\top")}
assert sel.selected_modules == {"\\top"}
sel.selected_members = {Id("\\top"): {Id("\\data")}}
assert sel.selected_members == {"\\top": {"\\data"}}
# even when the selection is in no design
loose = ys.Selection(False, False, None)
loose.selected_modules = {d.id_add("\\loose_name")}
assert len(loose.selected_modules) == 1
assert raises(ValueError, lambda: setattr(loose, "selected_modules", ["\\loose_name"]))

# a name that was kept still finds its object after the design is replaced
top, data = m.name, w.name
d.run_pass("design -save kept")
d.run_pass("design -load kept")
assert str(top) == "\\top" and d.module(top).wire(data).name == data

# a name whose id was freed and given to another one does not turn into it
d.run_pass("design -reset")
m = d.addModule("\\top")
gone = m.addWire("\\short_lived").name
m.remove({m.wire(gone)})
assert d.gc_twines() > 0
for i in range(8):
	m.addWire(f"\\later_{i}")
assert str(gone) == "\\short_lived" and m.wire(gone) is None

# a clone of one design's module can be added to another that gives its ids to other names
src = ys.Design()
a = src.addModule("\\copied")
a.avail_parameters = ["\\P_copied"]
a.set_string_attribute("\\note_copied", "x")
aw = a.addWire("\\w_copied", 2)
aw.port_input = True
aw.set_string_attribute("\\note_wire", "y")
a.fixup_ports()
ac = a.addCell("\\c_copied", "\\type_copied")
ac.setPort("\\port_copied", ys.SigSpec(aw))
ac.setParam("\\param_copied", Const(3, 8))
dst = ys.Design()
other = dst.addModule("\\resident")
for i in range(40):
	other.addWire(f"\\resident_{i}")
clone = a.clone()
clone_wire = clone.wire("\\w_copied")
dst.add(clone)
b = dst.module("\\copied")
assert b.rtlil_dump() == a.rtlil_dump()
assert b.name == clone.name == "\\copied" and b.wire("\\w_copied").name == clone_wire.name
assert [str(p) for p in b.ports] == ["\\w_copied"] and [str(p) for p in b.avail_parameters] == ["\\P_copied"]
assert str(b.cell("\\c_copied").type) == "\\type_copied"
dst.run_pass("check")
assert raises(ValueError, lambda: dst.add(a))
assert src.module("\\copied").wire("\\w_copied").name == aw.name

# a clone can outlast the design it came from
def temporary():
	scratch = ys.Design()
	helper = scratch.addModule("\\helper")
	helper.addWire("\\helper_wire", 2)
	return helper.clone()
kept = temporary()
unrelated = [ys.Design() for _ in range(50)]
dst.add(kept)
assert dst.module("\\helper").wire("\\helper_wire").name == "\\helper_wire"

# processes and memories too
with tempfile.TemporaryDirectory() as tmp:
	verilog = Path(tmp) / "clocked.v"
	verilog.write_text("""
(* note_module *) module clocked #(parameter WIDTH = 4) (input clk, we, input [1:0] sel, adr, input [WIDTH-1:0] din, output reg [WIDTH-1:0] dout);
	(* note_mem *) reg [WIDTH-1:0] ram [0:3];
	(* note_proc *) always @(posedge clk) begin
		if (we) ram[adr] <= din;
		case (sel)
			2'd0: dout <= ram[adr];
			2'd1: if (we) dout <= ~din;
		endcase
	end
endmodule
module sized #(parameter WIDTH = 4) ((* note_sized *) output [WIDTH-1:0] y);
	assign y = 0;
endmodule
""")
	src.run_pass(f"read_verilog {verilog}")
a = src.module("\\clocked")
rule = src.module("\\copied").addProcess("\\p").root_case
rule.set_string_attribute("src", "here")
assert rule.get_string_attribute("\\src") == rule.get_string_attribute(Id("\\src")) == "here"
assert len(a.processes) and len(a.memories) and "note_proc" in a.rtlil_dump() and "memwr" in a.rtlil_dump()
dst.add(a.clone())
b = dst.module("\\clocked")
assert b.rtlil_dump() == a.rtlil_dump()
for design in (src, dst):
	design.run_pass("proc; memory_collect")
assert b.rtlil_dump() == a.rtlil_dump()

# the copy still elaborates with other parameters, and keeps its attributes
dst.add(src.module("\\sized").clone())
user = dst.addModule("\\user")
user.addCell("\\u_sized", "\\sized").setParam("\\WIDTH", Const(6, 32))
dst.run_pass("hierarchy -top user")
sized = dst.module(user.cell("\\u_sized").type)
assert sized.wire("\\y").width == 6 and sized.wire("\\y").has_attribute("\\note_sized")

# a clone in no design keeps its names whatever happens to the source design
def saved_clone(forget):
	scratch = ys.Design()
	saved = scratch.addModule("\\saved")
	saved.addWire("\\saved_wire", 2).set_string_attribute("\\saved_note", "x")
	clone = saved.clone()
	expected = clone.rtlil_dump()
	forget(scratch, saved)
	refill = scratch.addModule("\\refill")
	for i in range(40):
		refill.addWire(f"\\refill_{i}")
	assert clone.wire("\\saved_wire").name == "\\saved_wire" and clone.rtlil_dump() == expected
	return scratch, clone, expected

def collect(design, module):
	design.remove(module)
	assert design.gc_twines() > 0

for forget in (lambda design, module: design.run_pass("design -reset"), collect):
	scratch, clone, expected = saved_clone(forget)
	held = clone.wire("\\saved_wire").attributes
	target = ys.Design()
	target.add(clone)
	assert target.module("\\saved").rtlil_dump() == expected
	held["\\held_note"] = Const(1, 1)
	assert target.module("\\saved").wire("\\saved_wire").has_attribute("\\held_note")
	scratch, clone, expected = saved_clone(forget)
	scratch.add(clone)
	assert scratch.module("\\saved").rtlil_dump() == expected
	scratch, clone, expected = saved_clone(forget)
	clone.design = scratch
	assert clone.rtlil_dump() == expected
	scratch.add(clone)
	assert scratch.module("\\saved").rtlil_dump() == expected

# and so do the objects read from a clone that was not kept
orphan = src.module("\\copied").clone().wire("\\w_copied")
assert orphan.name == "\\w_copied" and orphan.has_attribute("\\note_wire")
