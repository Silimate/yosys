// extern primitive opens no UDP, so table is still a name in lut
extern primitive udp_and(output y, input a, input b);

class lookup;
	bit [3:0] table;
endclass

module lut(input [1:0] sel, input [3:0] table, output y);
	assign y = table[sel];
endmodule

primitive udp_and(output y, input a, input b);
	table
		0 ? : 0;
		? 0 : 0;
		1 1 : 1;
	endtable
endprimitive

module top(input [1:0] sel, input [3:0] a, input b, input c,
		output y, output y_ref, output z, output z_ref);
	logic [3:0] table;
	assign table = ~a;
	lut l(.sel(sel), .table(table), .y(y));
	assign y_ref = ~a[sel];
	udp_and u(z, b, c);
	assign z_ref = b & c;
endmodule
