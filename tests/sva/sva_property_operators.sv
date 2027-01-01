// Property operators around sequences, which the importer reads by what violates them
module top (
	input clk,
	input reset,
	input start, stop, abort
);
	// busy from the cycle after start to the one after stop, for 3 cycles at most
	reg busy;
	reg [1:0] age;
	wire last = busy && (stop || age == 2);

	always @(posedge clk) begin
		if (reset || abort) begin
			busy <= 0;
			age <= 0;
		end else if (!busy) begin
			busy <= start;
			age <= 0;
		end else begin
			busy <= !last;
			age <= age + 1;
		end
	end

	default clocking @(posedge clk); endclocking
	default disable iff (reset);

	wire go = start && !busy && !abort;

	// an abort, which holds the property or violates it in the cycle it's on in
	assert property (accept_on (abort) go |=> busy);
	assert property (accept_on (abort) go |=> busy until last);
	assert property (not reject_on (abort) (go ##1 !busy && !abort));
	assert property (sync_reject_on (abort && !abort) (go ##1 busy) |-> age == 0);
	assume property (sync_reject_on (start && abort) busy || !busy);
	// each of the sides, or one of them
	assert property (go |=> busy and nexttime (!busy or age == 1));
	assert property (go implies nexttime busy);
	assert property (busy iff not !busy);
	assert property (if (busy) age <= 2 else go |=> age == 0);
	// for how long, and by when
	assert property (go |=> accept_on (abort) busy until_with last);
	assert property (go |-> s_eventually [1:4] !busy);
	assert property (go |-> not always [1:4] busy);
	assert property (!busy && !start |-> nexttime [1] !busy);
	// followed by
	assert property (not (go #=# !busy));
	assert property (go implies (go #-# nexttime busy));
	// weak and strong
	assert property (weak (go ##1 busy) or !go);
	assert property (go |-> strong (1 ##[2:4] !busy));

`ifdef FAIL
	assert property (accept_on (abort) go |=> busy until !busy && age == 1);
`endif
endmodule
