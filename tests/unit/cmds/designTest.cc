#include <gtest/gtest.h>
#include "kernel/yosys.h"
#include "kernel/rtlil.h"

YOSYS_NAMESPACE_BEGIN

namespace {

// Names have their own index in each design, so for some number of padding names the child's
// index in the importing design is the top's in the source design
TEST(DesignTest, ImportKeepsChildrenApartFromTop)
{
	for (int pads = 0; pads < 32; pads++) {
		RTLIL::Design design;
		RTLIL::Module *child = design.addModule("\\child"), *parent = design.addModule("\\parent");
		parent->addCell("\\c", child->name);
		Pass::call(&design, "design -stash import_source");
		for (int i = 0; i < pads; i++)
			design.twines().add(stringf("\\pad%d", i));
		Pass::call(&design, "design -import import_source -as gold parent");

		RTLIL::Module *gold = design.module("\\gold");
		ASSERT_NE(gold, nullptr);
		EXPECT_EQ(gold->cell("\\c")->type.str(), "\\gold.child") << pads << " padding names";
	}
}

} // namespace

YOSYS_NAMESPACE_END
