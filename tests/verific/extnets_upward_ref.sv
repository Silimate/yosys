// leaf reads core.d, a reference up to its parent by module name
module leaf(input logic clk, output logic r);
  always_ff @(posedge clk) r <= core.d;
endmodule

module core(input logic clk, d, output logic r);
  leaf u_leaf(.clk, .r);
endmodule

module gold(input logic clk, d, output logic r);
  always_ff @(posedge clk) r <= d;
endmodule
