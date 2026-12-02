create_clock -name clk -period 1 [get_ports clk]
create_generated_clock -name gclk -divide_by 2 -source [get_ports clk] [get_pins u_mid/u_mux/b]
set_case_analysis 0 [get_pins u_side/u_inv/a]
set_case_analysis 0 [get_pins u_wb/a]
