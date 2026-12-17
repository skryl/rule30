# Searching for circuits

[Reading guide](../README.md#reading-guide) · [Run the simulator](https://rule30.computer/)

Begin with the [build instructions](build.md). Run the commands from the root of the repository.

## Whole-tape search

[The pass runner](../research/general/pass_search/pass_search.py) tests whether one lookup table can read
every padded output slot and end marker on silent passes of the three-rule
pilot. It uses exact light cones from tick zero. It infers the table and
rejects a candidate when a single block must mean two different things.
A surviving table would still need phase and detector checks. See the
[proof plan](../research/project/proof_plan/README.md#what-the-first-search-rules-out) for the theorem,
the scope of the sweep and the next experiment.

```sh
make pass_fast
python3 -m research pass_search --width 2 --header 3 --left 4 --right 4 --tau 4
python3 -m research pass_search --sweep --max-width 6 --threads 4
python3 -m research pass_search --sweep --max-width 5 --context 2 --threads 4
python3 -m research pass_search --smt --width 4 --tau 8 --bound 2 --passes 1 --timeout 30000
```

The head and pass runners share the [SIMD kernels](../native/simd.hpp). Use
`--backend scalar`, `--backend avx2` or `--backend avx512` to select one.
The first command after the build finds eight assignments after the two
one-bit inputs and none after `00`. The SMT command permits arbitrary shared
exteriors over the finite light cones.

The native `--context c` option reads `c` additional cells on each side.
One decoder must work at initialization, across words and across passes.
The [context sweep](../results/context.jsonl) tested one or two neighboring
cells per side at widths 2–5. At radius two, 12,688 assignments passed
every silent first pass through input length four. All failed during the
second pass. These counts include repeated representations of periods.

## Independent alarm test

```sh
make silence
python3 -m research silence --threads 4
```

The [alarm sweep](../results/silence.jsonl) uses eight inputs for which Lean
proves the pilot never reaches its mark. Together, these inputs produce
all 32 five-cell header patterns by tick 384 for every layout in the
[specified family](../research/project/proof_plan/README.md#test-the-alarm-independently) with
nonalternating left periods. This excludes any fixed alarm on those
five cells, independently of the pass clock and decoder. The finite
sweep is computational evidence. The [stronger Lean theorem](../research/project/proof_plan/README.md#rule-out-the-five-cell-header-in-lean)
uses two longer inputs to remove all constraints on the trailer and the
right period. It does not read the sweep data.

## Arbitrary shared exteriors

The [boundary search](../research/general/boundary_search/boundary_search.py) tests all possible shared
exterior bits in the cones of the six one- and two-symbol inputs. The
[results](../results/boundary.jsonl) settle both previously timed-out Z3
queries computationally. No three-bit lookup table or four-bit exact code
works for the three clocks tested at each width. Four-bit flexible
tables pass this test at all three clocks. Each saved example fails on
the longer input `000` and on the second pass of `0`.

```sh
make exterior
python3 -m research boundary_search --threads 4
make replay  # optional independent cone search, requires AVX-512F
```

[The algorithm](../research/project/proof_plan/README.md#compress-the-right-exterior) packs a temporal
trace into one integer. The separate AVX-512 check packs independent
left exteriors into lanes and evolves complete spatial cones. Neither
command needs an SMT solver.

## Bounded head search

The native runner and [Z3 model](../research/general/search/search.py) seek a common **spatial block
code** for every input through a length bound. This differs from the
temporal compiler above. A candidate has three distinct width-w words
for 0, 1 and the end marker. Concatenate the input blocks and end marker
from site zero toward decreasing coordinates. Both periodic tails are
indexed outwards. The empty input determines the halt pattern on sites
1−d through 0, where d is the detector width.

At each multiple of the stride through the step bound, require the bit
at site zero to equal the tag head, or the halt pattern to occur if empty.
The detector is checked at **every** tick up to the first halt or the
horizon. Only the head and halt event are constrained. An exact light
cone supplies every predecessor, with no finite-ring artifacts.

```sh
python -m research search --rules '11,' --width 6 --period 6 --stride 10 --detector 4
python -m research experiments smt
make bench
python -m research experiments sweep > results/sweep.jsonl
python -m research experiments refine > results/refine.jsonl
```

The comma in `'11,'` means the two appendants are `11` and the empty word.
The SMT timeout is in milliseconds. Timeouts report `unknown`. The native
runner accepts `--backend auto|scalar|avx2|avx512`. It packs independent
candidates into 64, 256 or 512 bits and rejects batches as soon as possible.
Use `make OPENMP= fast` for a single-thread build and run with one thread.

The JSON field `tested` counts the Cartesian search space of 2^(3w+2p)
assignments for period length p, including forced and irrelevant bits.
The runner fixes mandatory initial head bits and counts unused tail bits
by multiplicity. Periods need not be minimal. The representative `code`
is deterministic for a given search. The search requires 3w+2p ≤ 63 and
enumerates all input words, so start with small bounds.

## Recorded results

The [sweep](../results/sweep.jsonl) tested the two-phase program `'11,'` with
block widths 2 through 8, clock strides 1 through 12, a four-cell detector
and two six-bit periods. Each surviving parameter pair was searched again
at the next bound. A failure persists at every larger bound.

| Maximum input length | Tag steps | Parameter pairs searched | Matching assignments |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 84 | 10,035 |
| 2 | 3 | 10 | 123 |
| 3 | 4 | 3 | 0 |

The [final refinement](../results/refine.jsonl) eliminates this particular
family of encodings. For instance, the [Z3 witness](../results/z3.json) at
width 6 and stride 10 reads 0 instead of 1 at tick 30 on input `1`.
All reported representative witnesses are replayed in Python.
These finite searches are experimental results, with no claim of a general
impossibility theorem.

[Benchmark](../results/benchmark.json) on an AMD EPYC 9V74 with GCC 14.2,
median of five runs for the width-6, stride-10 command above. Each backend
found the same two matches in a nominal space of 2^30 assignments.

| Backend | Threads | Median wall time |
| --- | ---: | ---: |
| Scalar bit slicing | 1 | 521 ms |
| AVX2 | 1 | 205 ms |
| AVX-512 | 1 | 239 ms |
| AVX-512 | 4 | 71 ms |
