CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
OPENMP ?= -fopenmp
PYTHON ?= python3

.PHONY: all test proofs check sweep bench replay watch-replay

all: bobbin_search duet_search scanner_search composition_search transfer_search bank_search address_search coupled_search programmable_search preload_fast lookup_fast orbit_fast diagonal_fast moving_fast wire_machine_fast queue_synth feedback_fast fast pass_fast exterior silence wire_fast clock_fast tide_seed hidden_tile_pin

scanner_search composition_search transfer_search preload_fast lookup_fast orbit_fast diagonal_fast moving_fast wire_machine_fast fast pass_fast silence wire_fast clock_fast feedback_fast queue_synth: %: native/%.cpp native/simd.hpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

composition_search transfer_search: native/transfer_word.hpp

bank_search address_search coupled_search: native/program_cycles.hpp

bobbin_search duet_search bank_search address_search coupled_search programmable_search: %: native/%.cpp
	$(CXX) $(CXXFLAGS) -std=c++20 -march=native $< -o $@

hidden_tile_pin chord_search repetition_search meter_search: native/simd.hpp
tide_seed hidden_tile_pin chord_search repetition_search meter_search: %: native/%.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

exterior: native/exterior.cpp
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@

# Optional second implementation. This explicit audit target needs AVX-512F.
exterior_replay: tests/native/exterior_replay.cpp
	$(CXX) $(CXXFLAGS) $(OPENMP) -mavx512f -mpopcnt $< -o $@

replay: exterior_replay
	$(PYTHON) -m research boundary_search --replay

watch-replay: tests/native/watch_certificate.cpp
	@set -eu; work=$$(mktemp -d); trap 'rm -rf "$$work"' EXIT; \
	$(CXX) $(CXXFLAGS) $< -o "$$work/watch"; "$$work/watch"

proofs:
	lake build
	lake env lean tests/Namespace.lean
	lake env lean tests/Audit.lean

test: all
	$(PYTHON) -m unittest discover -s tests -v

check: proofs test watch-replay
	$(PYTHON) tests/crosscheck.py
	$(PYTHON) tests/crosscheck_sheet.py

sweep: fast
	$(PYTHON) -m research experiments sweep

bench: fast
	$(PYTHON) -m research experiments bench

.PHONY: research-check site-check site-browser site-kernel site-offline site-storage
site-kernel:
	sh scripts/site/build-kernel.sh

site-storage: orbit_fast preload_fast
	$(PYTHON) scripts/site/storage-data.py
	$(PYTHON) scripts/site/memory-data.py
	$(PYTHON) scripts/site/growth-data.py
	$(PYTHON) scripts/site/watch-pace.py
	$(PYTHON) scripts/site/controller-data.py
	$(PYTHON) scripts/site/observe-data.py
	$(PYTHON) scripts/site/returning-data.py
	$(PYTHON) scripts/site/four-data.py
	$(PYTHON) scripts/site/receiver-data.py
	$(PYTHON) scripts/site/trial-data.py
	$(PYTHON) scripts/site/ping-data.py
	$(PYTHON) scripts/site/holly-data.py
	$(PYTHON) scripts/site/vote-data.py
	$(PYTHON) scripts/site/station-data.py
	$(PYTHON) scripts/site/four-station-data.py

site-offline:
	$(PYTHON) scripts/site/return-data.py
	node scripts/site/offline.cjs

research-check:
	$(PYTHON) -m research.catalog --check
	$(PYTHON) scripts/site/structure-index.py --check
	node scripts/site/structure-guide.mjs --check

site-check: research-check clock_fast orbit_fast preload_fast hidden_tile_pin
	node tests/site/structures.mjs
	PYTHON=$(PYTHON) node tests/site/site.mjs

site-browser: site-check
	node tests/site/site_browser.cjs

.PHONY: whitepaper demo-gif
whitepaper:
	@set -eu; work=$$(mktemp -d); trap 'rm -rf "$$work"' EXIT; \
	node paper/traces.mjs "$$work"; \
	(cd "$$work" && export TEXINPUTS="$(CURDIR)/paper:" && \
	 xelatex -halt-on-error -interaction=nonstopmode "$(CURDIR)/paper/computer.tex" && \
	 xelatex -halt-on-error -interaction=nonstopmode "$(CURDIR)/paper/computer.tex"); \
	cp "$$work/computer.pdf" docs/rule30-computer.pdf

demo-gif:
	ffmpeg -v error -y -i docs/rule30-demo.mp4 -filter_complex \
	    '[0:v]setpts=PTS/3,fps=6,scale=800:-2:flags=lanczos,tpad=stop_mode=clone:stop_duration=1.5,split[a][b];[a]palettegen=max_colors=96:stats_mode=full[p];[b][p]paletteuse=dither=none' \
	    -loop 0 docs/rule30-demo.gif

.PHONY: canal-rigidity
canal-rigidity:
	@set -eu; work=$$(mktemp -d); trap 'rm -rf "$$work"' EXIT; \
	$(CXX) $(CXXFLAGS) native/watch_head_canal_rigidity.cpp -o "$$work/search"; \
	"$$work/search" "$$work/canal.bin"; \
	$(PYTHON) -m research watch_head_canal_rigidity "$$work/canal.bin"
