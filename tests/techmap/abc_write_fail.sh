#!/usr/bin/env bash
# abc must stop when it cannot write the whole netlist, as ABC maps a netlist that is cut short as if it were whole

# No file may grow past 16 blocks, and this netlist needs more. With XFSZ ignored the write then fails, as on a
# full disk; otherwise the signal would end Yosys.
trap '' XFSZ
ulimit -f 16

error=$(echo 'module top(input [7:0] a, b, output [15:0] y); assign y = a * b; endmodule' |
	${YOSYS} -f verilog - -p 'hierarchy -top top; techmap; abc -g AND' 2>&1 |
	grep '^ERROR: Writing .*/input.blif failed: ') || exit 1

# What was written of the netlist is removed, or it would keep the disk full
netlist=${error#ERROR: Writing }
test ! -e "${netlist% failed: *}"
