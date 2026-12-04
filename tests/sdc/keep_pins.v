module mux2(input a, input b, input s, output y);
	assign y = s ? b : a;
endmodule

module inv(input a, output y);
	assign y = ~a;
endmodule

module buffer(input a, output y);
	assign y = a;
endmodule

(* whitebox *)
module wbuf(input a, output y);
	assign y = a;
endmodule

module mid(input a, input b, input s, output y);
	wire m;
	mux2 u_mux(.a(a), .b(b), .s(s), .y(m));
	buffer u_buf(.a(m), .y(y));
endmodule

module side(input a, input b, input s, output y);
	wire n;
	inv u_inv(.a(a), .y(n));
	mux2 u_mux(.a(n), .b(b), .s(s), .y(y));
endmodule

module top(input clk, input a, input b, input s, output y, output z, output w, output v);
	mid u_mid(.a(a), .b(clk), .s(s), .y(y));
	side u_side(.a(a), .b(b), .s(s), .y(z));
	wbuf u_wb(.a(a), .y(w));
	wbuf u_wb2(.a(b), .y(v));
endmodule
