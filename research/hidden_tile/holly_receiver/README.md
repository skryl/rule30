# Searching for a shared pulse receiver

[The nine-state return](../holly_nine_return/README.md) uses a single 585-site receiver to turn nine different arrival times into nine spatial messages. The search here accepts any two to sixteen distinct delays on the same period-101 lane. Finding distinct messages is one part of a return. A further common control must place those messages back in the original register.

## Reproduce a search

Run the following commands from the project root. The C++ search uses AVX-512 when the compiler enables it. Omitting `-march=native` gives a portable scalar build on a typical x86-64 compiler.

```sh
c++ -std=c++20 -O3 -march=native native/hidden_tile_holly_receiver.cpp -o /tmp/receiver
HOLLY_PREFIX=0011101010001111 /tmp/receiver 256 640 3 40 20 80 2 0 4 9 1 7 10 8 3 6 > /tmp/faces
awk '$4-$2>=18 && $3-$2<=9 && $1>503' /tmp/faces | head -12 | python -m research hidden_tile_holly_receiver 0 4 9 1 7 10 8 3 6
python -m unittest discover -s tests -p test_hidden_tile_holly_receiver.py
```

The example starts with the easternmost 16 bits of the existing receiver. The prefix is optional. A run with GCC found a 506-cell receiver at tick 379 among the qualified candidates. The test reproduces the exact [Lean chart](../../../Rule30/HiddenTileHollyNineChart.lean) including every five-bit edge step, all nine 24-bit messages, and the common boundary clock.

The C++ arguments are beam width, maximum receiver length, random seed, spread penalty, minimum-gap weight, ranking noise, reward for a late common split, then the delays in label order. The output gives length, earliest pairwise split time, latest split time, shortest certified horizon, smallest individual margin, and a hexadecimal receiver with its westernmost bit least significant. The Python validator tests finishes from the earliest split back through three previous times. It outputs length, finish time, face, then a decimal message for each label. For wider targets, increase `--bits` and `--distinct` together. For longer traces, recompile with e.g. `-DHOLLY_TRACE_BLOCKS=24` for 1,536 ticks.

A 16-delay search can start with the following command. This is a search target. It does not establish a sixteen-state return.

```sh
/tmp/receiver 512 1290 42 25 30 110 2 $(seq 0 15) > /tmp/faces16
python -m research hidden_tile_holly_receiver --bits 32 --distinct 16 $(seq 0 15) < /tmp/faces16
```

## Geometry and ranking

Work in the coordinate frame moving one site east per tick. The comoving local rule at a site is its old value XOR the OR of its next two eastern neighbors. The stock phase at the receiver contact is 93. For delay `m`, the stock advances by 11 per tick until time `9m`. Then bit `2m` flips. Only the first `2m+2` cells from the contact are guaranteed. Every following cell can be arbitrary. The two receiver cells immediately west of contact must match stock phases 91 and 92.

To add a western site, choose its initial bit. The entire new trace is a prefix XOR of the OR of the two traces to its east. Each vector operation covers 64 times on eight candidate labels. A separate calculation bounds how long arbitrary eastern cells cannot affect each trace. It propagates a known prefix and a set of allowed five-bit suffixes, using the transition in [Nine.Edge](../../../Rule30/HiddenTileHollyNineEdge.lean).

For each label the search compares its last reliable time to its latest first difference from any other label. It rewards large margins, penalizes negative margins quadratically, and prefers a small range of pairwise split times. Random perturbations of scores keep alternative prefixes in the beam. These are heuristics. The Python pass recomputes every retained candidate without the beam, checks agreement of the western pair before every tick, and verifies sufficient known width and distinct low bits at the common deadline. A successful candidate still needs its own formal proof and integration with landing and launch.
