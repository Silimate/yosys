// Only static makes a constraint static: default and local prototypes take plain bodies
class packet;
	rand bit [3:0] len;
	default constraint c_default;
	local constraint c_local;
	static constraint c_static;
endclass

constraint packet::c_default { len < 4'd8; }
constraint packet::c_local { len > 4'd0; }
static constraint packet::c_static { len != 4'd3; }
