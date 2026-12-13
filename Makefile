CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
OPENMP ?= -fopenmp
PYTHON ?= python3

.PHONY: all test proofs check sweep bench

all: fast pass_fast

fast pass_fast: %: %.cpp simd.hpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

proofs:
	lake build
	lake env lean tests/Audit.lean

test: fast pass_fast
	$(PYTHON) -m unittest discover -s tests -v

check: proofs test
	$(PYTHON) tests/crosscheck.py

sweep: fast
	$(PYTHON) experiments.py sweep

bench: fast
	$(PYTHON) experiments.py bench
