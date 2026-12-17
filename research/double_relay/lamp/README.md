# Reading live queue heads and detecting the first empty packet

One column at **−500** reports every head and detects an empty queue.
There is a second, independent detector using only four samples at
**−535**. The proofs check every tick of the same Rule 30 orbit.
No input, clock phase, period, command sequence or choice of inspection
times is supplied to either reader.

For the cyclic tag program **(0, 10, 1)** the ordinary source and
the [two detectors](../../../Rule30/DoubleRelayLampExamples.lean) agree as follows.

| Input | Live heads through step 7 | First empty step | First at −535 | First at −500 |
| --- | --- | ---: | ---: | ---: |
| 00 | 00 | 2 | 40649 | 41098 |
| 01 | 01101101 | never | never | never |
| 10 | 100 | 3 | 60347 | 60796 |
| 11 | 110100 | 6 | 119441 | 119890 |

All four use a common installation outside sites −2 through 31.
The live frame ends at 19698i + 14834 for source step i. If the first
empty step is a positive integer n, the first empty signal occurs at
19698n + 1253 on −535 and 19698n + 1702 on −500. Both subsequently
repeat every 6566 ticks. The new detectors need a previous pass.
For an initially empty queue they first fire on the **second** pass,
at 7819 and 8268. A separate spatial word detects even the initial
empty packet at tick 1118.

## Four readings at −535

For every t with enough history, test the following four bits.

| Lag behind t | 1853 | 1752 | 101 | 0 |
| --- | ---: | ---: | ---: | ---: |
| Required bit | 0 | 1 | 0 | 1 |

The last pair is a rise on the normally repeating 101-tick background.
The first pair straddles the preceding seam at offsets 5966 and 6067.
Together they rule out any spurious match, including during loading.
[View.rise](../../../Rule30/DoubleTapePentRise.lean) proves this for **any**
sequence of 10-command Pent maps, with arbitrary bits before offset
1118 in each pass. A zero at pass j is reported at 6566j + 1253 for
j > 0. This advances the [four-sample Pulse](../../double_tape_pent/pulse/README.md)
by 4781 ticks. The earlier first-pass latency bound still holds.

## All five labels at −500

Test one high at a candidate seam u and seven lows at offsets
**101, 202, 303, 404, 429, 438, 466** before u. Together with the
[FiveRead symbol test](../../double_tape_pent/five_read/README.md), these eight
readings replace a run of 429 equalities. The last three lows select
one residue modulo 101 among the 429 possible near misses. The other
lows exclude each of the four wrong whole-period shifts.

On every tick t check two possible alignments. Each is an independent
finite-window test. Let h be the start of a candidate symbol.

| Test | Seam u | Start h | Report for pass j |
| --- | --- | --- | --- |
| Ordinary | t | t − 4872 | 6566j + 6069 |
| Quick | t − 2199 | t − 505 | 6566j + 1702, j > 0 |

In order q = 0 through 4, check the positions h + 404 − 101q. Take
the first low and require a high 101 ticks after it. The quick test
needs only 2666 consecutive samples. [Alignment](../../../Rule30/DoubleTapePentFiveEarly.lean)
and [both timing laws](../../../Rule30/DoubleTapePentFiveQuick.lean) hold even
if the entire column before the designated low in each pass is arbitrary.

## Keeping zero exclusive to emptiness

Each live source instruction sends **x, x, y** with x and y distinct
and nonzero. The empty queue sends three zeros. For a live instruction
the head is 1 exactly for (1,3), (2,1), (2,4), (3,4), (4,2).
The [finite table](../../../Rule30/DoubleRelayLamp.lean) uses a permutation of
the four live labels chosen by the head truth table. All 16 functions
work. A third command restores the logical label and makes the
prescribed state transition.

A quick zero is the empty signal. For a quick y at t, take equal
ordinary labels x at t − 8765 and t − 2199, requiring x nonzero and
different from y. The [frame proof](../../../Rule30/DoubleRelayLampFrame.lean)
excludes false triples, even across live and drained commands.
[Book.correct](../../../Rule30/DoubleRelayLampBook.lean) applies to every
[Badge phase table](../badge/README.md), including the full family
of [625 restart rules](../renew/README.md). The spatial detector,
the four-sample detector and the head column all refer to one seed.

```sh
make orbit_fast preload_fast
python3 -m research double_relay_lamp
python3 -m unittest tests.python.double_relay.test_double_relay_lamp
lake build Rule30.DoubleRelayLampExamples
```

The [replay](double_relay_lamp.py) evolves finite prefixes. Lean
covers every time and supplies periodic encodings for periodic tables.
The number of live queue possibilities per phase is still at most four.
The faster timing and smaller tests do not increase the storage bound.
