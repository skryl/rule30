CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
OPENMP ?= -fopenmp
PYTHON ?= python3

.PHONY: all test proofs check sweep bench

all: fast

fast: fast.cpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

proofs:
	lake build
	lake env lean tests/Audit.lean

test: fast
	$(PYTHON) -m unittest discover -s tests -v

check: proofs test
	$(PYTHON) tests/crosscheck.py

sweep: fast
	$(PYTHON) experiments.py sweep

bench: fast
	$(PYTHON) experiments.py bench
