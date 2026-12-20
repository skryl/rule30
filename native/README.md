# Native search tools

Run the commands from the repository root. The [Makefile](../Makefile)
builds executables there so the [Python studies](../research/README.md)
can call them. Build just the tools you need, or use `make all` for the
standard set.

## Try a small search

Use GNU Make and GCC to repeat the first search in
[sweep.jsonl](../results/sweep.jsonl). This example selects the scalar
backend so it can run without AVX instructions.

```sh
make fast
./fast --rules '11,' --bound 2 --steps 2 --width 2 --period 6 \
  --stride 1 --detector 4 --threads 1 --backend scalar
```

The comma separates the word `11` from an empty word. Of 262,144 possible
encodings, none meets the specified head and halt tests at these bounds.
See the [search guide](../guide/search.md) for the layout and larger runs.

## Choose a tool

The Python commands use Python 3.10 or later. Build the executable named
after the source file before running its Python command. For example,
run `make pass_fast` before `python3 -m research pass_search`.

| Source | What to try |
| --- | --- |
| [fast.cpp](fast.cpp) | Compare bounded head searches using [experiments.py](../research/general/experiments/experiments.py). |
| [pass_fast.cpp](pass_fast.cpp) | `python3 -m research pass_search` tests one decoder across entire queue passes. |
| [wire_fast.cpp](wire_fast.cpp) | `python3 -m research wire --search` finds returning words that fit together. |
| [clock_fast.cpp](clock_fast.cpp) | `python3 -m research fanout --search 4 --sites 512` locates four clock signals. |
| [exterior.cpp](exterior.cpp) | `python3 -m research boundary_search` tests shared bits outside the input. |

## Compiler and CPU choices

* Most Makefile targets use C++17. Several searches, including
  [bobbin_search.cpp](bobbin_search.cpp), use C++20 and `-march=native`.
  Rebuild those binaries on the machine that will run them.
* OpenMP is enabled for `fast` and `pass_fast`. For a single-thread build use
  `make -B OPENMP= fast pass_fast` and run with `--threads 1`.
* [simd.hpp](simd.hpp) selects AVX-512F or AVX2 with POPCNT on supported
  x86 CPUs and otherwise uses the scalar implementation. The AVX-512 path
  in [hidden_tile_pin.cpp](hidden_tile_pin.cpp) also needs BW and VBMI.
* The optional `make replay` runs the [independent exterior search](../tests/native/exterior_replay.cpp)
  on two [saved cases](../results/boundary.jsonl). It requires AVX-512F and POPCNT.

See the [build guide](../guide/build.md) for dependencies and test targets.
The [results guide](../results/README.md) explains the saved outputs.

## Inverting a known boundary history

`preload_fast` takes a tick count, a periodic sequence of two-bit
boundary values in forward time, and the required final word. The low
bit of each boundary value is the immediate neighbor. The program
prints the backend and the initial word that reaches the target.

For large inputs the AVX2 and AVX-512 paths undo 512 ticks at a time.
Let t number the inverse stages starting at zero and j number sites
from the right end of the word. Each restored bit takes the preceding
stage at j and XORs it with the OR of its two already restored neighbors.
Along a diagonal of fixed t+j, all these operands are ready.

The kernel processes eight groups of 64 stages. Within a group, one
64-bit lane stores a diagonal. Lane g trails the first by 127g diagonal
iterations. This delay lets each lane take all 64 input bits from the
preceding lane once per block, with no cross-lane operations in the
inner loop. Remaining ticks use the short-history table.

```sh
make preload_fast
python3 -m unittest tests.python.general.test_preload
```

The test evolves each result forward with an independent implementation
of Rule 30. It covers the scalar path, both SIMD backends when supported,
and automatic selection, including non-byte-aligned lengths.
