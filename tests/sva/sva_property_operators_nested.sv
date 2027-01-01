// Properties whose violation depends on how two parts of one attempt end
module top (
	input clk,
	input a, b, c
);
	default clocking @(posedge clk); endclocking

	// what each says of a and b is so of any trace: one side or the other holds
	assert property ((a ##1 b) or not (a ##1 b));
	assert property ((a |=> b) or (a ##1 !b));
	assert property ((a |=> b) iff not (a ##1 !b));
	assert property ((a |=> b |=> c) implies not (a ##1 b ##1 !c));
	assert property (not ((a ##[1:2] b) and not (a ##1 b or a ##2 b)));
	assert property ((a[*2] #-# nexttime b) iff (a ##1 a ##1 b));
	// some match, or every one
	assert property ((a ##[1:2] b #-# c) iff not (a ##[1:2] b |-> not c));
	assert property ((always [0:2] a) implies a[*3]);

`ifdef FAIL
	// only an attempt that ends each side differently violates it
	assert property ((a |=> b) or (a |=> c));
`endif
endmodule
