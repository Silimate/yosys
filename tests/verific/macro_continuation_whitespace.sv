`define SPACE 1 \ 
	+ 2
`define TAB 1 \	
	+ 4
`define FORMFEED 1 \
	+ 8
// inside a string the backslash must be flush against the newline
`define SPACED_STRING "a\ 
`define AFTER_STRING 5
`define FLUSH_STRING "a\
b"
// a backslash that ends an escaped name is part of the name, so it ends the macro
`define ESCAPED \w\ 
`define AFTER_ESCAPED 6
// only the line's last backslash continues the macro
`define ESCAPED_THEN_SPACED \w\ + 1 \ 
	+ 2
module top(input [3:0] a, output [3:0] y, y_tab, y_ff, y_string, y_esc, y_esc_cont,
		output [15:0] flush_string);
	wire [3:0] \w\ = a;
	assign y = `SPACE;
	assign y_tab = `TAB;
	assign y_ff = `FORMFEED;
	assign y_string = `AFTER_STRING;
	assign y_esc = `AFTER_ESCAPED + `ESCAPED;
	assign y_esc_cont = `ESCAPED_THEN_SPACED;
	assign flush_string = `FLUSH_STRING;
endmodule
