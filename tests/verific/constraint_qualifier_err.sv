// A default prototype is not static, so a static body does not match it
class packet;
	rand bit [3:0] len;
	default constraint c_default;
endclass

static constraint packet::c_default { len < 4'd8; }
