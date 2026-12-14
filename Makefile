CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
OPENMP ?= -fopenmp
PYTHON ?= python3

.PHONY: all test proofs check sweep bench replay

all: fast pass_fast exterior silence wire_fast clock_fast

fast pass_fast silence wire_fast clock_fast: %: %.cpp simd.hpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

exterior: exterior.cpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

# Optional second implementation. This explicit audit target needs AVX-512F.
exterior_replay: tests/exterior_replay.cpp
	$(CXX) $(CXXFLAGS) $(OPENMP) -mavx512f -mpopcnt $< -o $@

replay: exterior_replay
	$(PYTHON) boundary_search.py --replay

proofs:
	lake build
	lake env lean tests/Audit.lean

test: all
	$(PYTHON) -m unittest discover -s tests -v

check: proofs test
	$(PYTHON) tests/crosscheck.py

sweep: fast
	$(PYTHON) experiments.py sweep

bench: fast
	$(PYTHON) experiments.py bench

.PHONY: site-check site-browser
site-check: clock_fast
	PYTHON=$(PYTHON) node tests/site.mjs

site-browser: site-check
	node tests/site_browser.cjs
