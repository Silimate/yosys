set(frontends_sources verilogFrontendTest.cc)
set(frontends_components hierarchy)
if (YOSYS_ENABLE_VERIFIC AND "systemverilog" IN_LIST YOSYS_VERIFIC_FEATURES)
	list(APPEND frontends_sources verificImportTest.cc)
	list(APPEND frontends_components read_verific flatten opt_clean)
endif()
yosys_gtest(frontends
	${frontends_sources}
	COMPONENTS
		${frontends_components}
)
