# Archived section searches

The original partial four-bit proof is preserved here. Use the
[integrated proof and replay](../../research/compass/four/README.md) for the completed
compiler, Lean kernel checks of all keys and inputs, and the converse
bound on raw operations.

The [search](tracefour.cpp) and [table](tf8) predate the proof.
To recreate the table in a separate file, run from this directory

```sh
g++ -std=c++20 -O3 -march=native tracefour.cpp -o /tmp/tracefour
/tmp/tracefour 8 48 50000000 > /tmp/tracefour.out
cmp tf8 /tmp/tracefour.out
g++ -std=c++20 -O3 -march=native checkallfour.cpp -o /tmp/checkallfour
/tmp/checkallfour < tf8
```

The native search needs carry-less multiplication and an x86 compiler
with the required intrinsics. The Lean verification is independent of
the search. Other scratch files in this directory remain experimental.
