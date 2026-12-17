# Can Rule 30 read a bit it just wrote?

**For three rotations of a small queue, yes.** These are finite experiments
with fixed readers. A shared template was synthesized for each size, using the
desired finite truth tables for all inputs and a set of interventions. The
ordinary runs use one initial row and zero outside it. No cell is reset
and no new commands enter during a run.

This is a different encoding from the [programmable register](../register/README.md).
There is no instruction that transfers data between the two constructions.

**Why change the update rule?** Even if this particular queue ran forever,
[its exact cycle lengths](../bounds/README.md#the-nand-queue-has-short-cycles-even-if-it-runs-forever)
would be divisors greater than one of $2n+1$ for $n$ queue bits. The
experiment tests physical feedback. The larger goal needs a richer way
to process the data.

## The test

Take a register bit `r`, a queue head `a` and the rest of the queue `w`.
At each sample the desired next state is

$$
(r,\;a::w)\;\longmapsto\;(a,\;w\mathbin{+\!\!+}[\neg(r\land a)]).
$$

One step remembers the old head, shifts the queue and writes NAND of the two
old operands at the tail. The new tail should reach the head after another
$n-1$ updates. If the register then contains 1, changing what the head reads
should change the next write.

| Queue bits $n$ | Initial states | Sites for the register and queue | Ticks per update | Updates | Last tick |
| ---: | ---: | --- | ---: | ---: | ---: |
| 2 | 8 | 0, 24, 48 | 192 | 6 | 1,152 |
| 3 | 16 | 0, 25, 50, 75 | 225 | 9 | 2,025 |
| 4 | 32 | 0, 23, 46, 69, 92 and matching sites 6,074 cells to the right | 230 | 12 | 2,760 |

For sizes 2 and 3, each bit is the value of one physical cell. For size 4,
each bit is the **XOR of two fixed cells**, computed by the reader. The two
strips are separated so their cones stay independent throughout the test.
They belong to a single row. A second copy of each input bit is present one site
to the right of the initially blank secondary probes. The XOR reader
contributes to the result and needs to be included in any comparison of power.

In [queues.json](../../../docs/queues.json) the leftmost character of `patch` is
at the negative of the last tick. Read left to right. Fill the `x` characters
with the register followed by the queue. For size 4 repeat the same fill for
`second`, starting 6,074 positions later. All unspecified cells are zero.
All inputs of a given size share every other cell.

## Did the earlier write matter?

Start with `1 | 11`. At tick 192 site 48 holds 0. At tick 384 site 24 reads
that 0. At tick 576 site 48 holds 1. Inspect separate copies of this run,
flipping a single raw cell just **after** each selected sample.

| Copy | First write at 192 | Head at 384 | Later write at 576 |
| --- | ---: | ---: | ---: |
| Ordinary orbit | 0 | 0 | 1 |
| Flip the write | 0 | 1 | 0 |
| Flip the head | 0 | 0 | 0 |
| Flip both | 0 | 1 | 1 |

For every size, start with an all-ones queue and either register value $r$.
Write $u,v$ for the two flip flags. The three observed bits are
$\neg r$, $(\neg r)\oplus u$ and $r\oplus u\oplus v$. Even in the four-bit
case these **three** observations hold on the primary strip alone. All
diagnostic flips are there too. These interventions demonstrate dependence on
the indicated physical cells in these contexts. Other routes for information
inside the cone are possible. The experiment does not identify a clean wire
or certify a standalone gate on every surrounding configuration.

The check covers every initial state in the ordinary run, every combination
of flips with an all-ones queue, and an extra first-write flip on the other
two-bit queue states. There are 20, 22 and 38 traces, respectively, for
**854 state samples** including tick zero. Only the ordinary runs are
uninterrupted Rule 30 orbits.

## Where the examples fail

Leave the initial row unchanged and take one more sample. The first two
templates fail on 7 of 8 and 15 of 16 ordinary inputs, respectively. The
paired template fails on all 32. All-zero inputs give these counterexamples.

| Input | Tick | Expected | Observed |
| --- | ---: | --- | --- |
| `000` | 1,344 | `011` | `101` |
| `0000` | 2,250 | `0111` | `1011` |
| `00000` | 2,990 | `01111` | `10101` |

The fixture includes initial constants selected separately for each later
sample. Its length grows with the requested horizon. An induction would need
the same representation to work again after each update, with no additional
fitted cells for future samples. A fixed-length queue is itself finite-state.
The [universality plan](../../project/proof_plan/README.md) additionally requires growing storage,
data-dependent control and a faithful halting signal.

## How the search works

First, [a bit-sliced search](../../../native/feedback_fast.cpp) tried the same pair of
binary codewords in every slot, in either spatial order, trying every
offset where they differ as a possible probe. We tried widths $b=3,\ldots,6$,
$n=2,3,4$ and every integer stride from $(n+1)b$ through $(n+2)b$. The
left tail was blank or a phase of the period-28 carrier. The right was
blank or a phase of the period-48 wire blank. Among 303,525,600 layouts
(889,432,320 probe assignments), only 16 probes passed one update for
every input. All 16 failed on some input at the second update. No full
codeword match survived the first. This is a [search record](../../../results/feedback.jsonl)
for a particular family.

[The second search](../../../native/queue_synth.cpp) leaves room between probes for fixed
bits. Put $y_i(t)=x_t(i+t)$ for the physical Rule 30 row $x_t$. Then

$$
 y_i(t+1)=y_i(t)\oplus(y_{i+1}(t)\lor y_{i+2}(t)).
$$

A site $jB$ at sample $k$ is column $jB-kT$ in these coordinates, for
spacing $B$ and stride $T$. With $T\ge(n+1)B$, successive samples can be
solved in decreasing column order, from the tail to the register. Farther
left initial choices can never change a solved column. Two right-hand
traces suffice to test a new block of $B$ bits. Search many blocks in
parallel, testing the **same** block against every input and diagnostic
case. The paired search matches two signatures whose XOR equals the desired
truth table. Extra constraints make the second site zero for the three
response bits in the table above.

This greedy method may fail to find a next block. It neither guarantees
an extension nor proves that none exists for other prefixes.

## Reproduce

```sh
make feedback_fast queue_synth
python3 -m research feedback --sweep
./queue_synth --queue 2
./queue_synth --queue 3
./queue_synth --queue 4 --reader xor
python3 -m research stationary
python3 -m research stationary 111 --flags 1
python3 -m research stationary --scalar
make check
```

The native searches select AVX-512, AVX2 or a portable 64-bit fallback.
Use `--backend scalar` to force that fallback. The synthesis output is
one JSON object per invocation. [stationary.py](stationary.py) replays
the archived rows independently as packed integers or, with `--scalar`,
cell by cell in the original physical frame.

[FixedQueue.lean](../../../Rule30/FixedQueue.lean) proves the packed update and
interventions agree with ordinary Rule 30 on the integer line. The
`two_orbit`, `three_orbit` and `four_orbit` theorems cover every claimed
ordinary sample. The `causal_*` theorems and `primary_response` cover the
crossed tests. The three `*_limit` theorems verify the all-zero failures.
A [test](../../../tests/python/general/test_stationary.py) matches the JSON and Lean constants,
including all initial data positions. The proof uses kernel reduction and
does not rely on the native search or on Python.
