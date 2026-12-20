# One fixed cell and eight ticks

Watch **site −6**. Shift in its value every tick, starting at tick zero.
Report when the last eight samples are **01101101** in chronological
order. This works on the ordinary Rule 30 orbit of the counter boards
below. The observer needs no moving coordinate, schedule, decoded count
or second row. It can stop watching after the first report.

This solves detection for **finite, supplied** scripts with no prescribed
bound on the count or the number of arithmetic operations. The counter
can make decisions during the run. The last test is still placed during
setup. An unbounded interpreter that chooses when to send its halt
signal remains open.

## Try it

Run these commands from the repository root. The compiled runner selects
an available vector backend. The replay reports the **start** of the
word, so a live detector knows the answer seven ticks later.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_clock_rail_vertical adaptive '1?!' 0
python -m research.general.grid_revisit.grid_revisit_clock_rail_vertical adaptive '1?!' 1
python -m research.general.grid_revisit.grid_revisit_clock_rail_vertical adaptive '1?!' 0 --flip 0
python -m research.general.grid_revisit.grid_revisit_clock_rail_vertical arithmetic '' --threshold 1
python -m research.general.grid_revisit.grid_revisit_clock_rail_vertical neighbor 1 1
python -m unittest tests.python.general.test_grid_revisit_clock_rail_vertical
```

The [adaptive counter](CLOCK_RAIL_COUNTER.md) begins with an empty
accumulator and one input bit. The first instruction `1` adds the
input bit. The second, `?`, replaces the count with its positive
predicate. The third, `!`, replaces the count with its zero predicate.
A terminal test sends the answer down the rail. The two unedited rows
differ only at the input cell. No part of the compiler runs the script.

| Input | Diagnostic change | Three control bits | First match at −6 |
| --- | --- | --- | --- |
| 0 | none | 001 | never |
| 1 | none | 110 | 258394–258401 |
| 0 | flip one copy of the first test | 010 | 258394–258401 |
| 1 | flip one copy of the first test | 101 | none through 260539 |

These are actual AVX-512 replays. Control bits are observed separately
for diagnosis and have no role in scanning the column. The edit follows
the first reading and precedes the other two. The all-time Lean theorem
covers the two ordinary runs. Silence on a bounded replay alone would
not prove permanent silence.

## Why this works

1. The idle rail has a 713-cell spatial period and a 15-tick period
   in a moving frame. Every stationary column reads the same 10,695-bit
   cycle up to a phase shift. **All 128 seven-bit words occur** at each
   column, in every full period. The eight-bit word above never occurs
   in that cycle. This is a lower bound for contiguous tests of one
   idle column. It says nothing about sparse samples or wider detectors.
2. An emitted pulse reaches the end of each block after 495 or 510
   ticks, depending on its speed bit. The alignment in these boards
   puts a low at site −6. Seven subsequent samples forced by the
   pulse give 1101101, at both speeds.
3. The input contains a finite closing section, with an alternating
   western and blank eastern exterior. On a rejected computation the
   closing section reaches the column before the signal. The proof
   checks all windows crossing that transition and the entire infinite
   future. An accepted computation produces the word before closure.
4. In the adaptive installation the final nonzero bit selects the
   slower pulse. The receiver spacing uses the instruction widths
   and durations, independently of all intermediate test results. The
   terminal count is zero exactly when the column ever matches.

The same word detects the OR of two [adjacent input
cells](CLOCK_RAIL.md) at site **0** with no closing section. At the
smallest scale, scanning begins on tick zero. One high first reports
at 100527 and two highs at 111222 in the replay. The all-low input
stays silent. The starting sites of the inputs can be arbitrarily far
from the fixed observer.

## Thresholds and a separate numerical reader

A second installation supports legal `+`, `-`, `.` scripts from zero,
including the empty script. A decrement requires a positive count.
The shorter zero-only version repeats each command 78 times and
sets spacing parameter `c = 44`. The threshold version uses 218 copies
and `c = 218z + 44`. The alarm rings exactly when enabled and the
final count `v` is at most the requested bound `z`. Inhibition is
one additional supplied control. The installer uses the public
script length and the bound to compute the closure time `r`.

For the threshold version an accepted value guarantees a start at
`T = r − 1913 − 10695(z − v)`. The first start `t` lies between
`T − 1536` and `T`, inclusive. The intervals are disjoint. Consequently
an **external** numerical reader can recover the accepted count with

```text
v = z − floor((r − 1913 − t) / 10695).
```

Taking the instruction count as the bound covers every legal script.
The physical alarm is just the eight samples. Computing a timestamp
and doing the subtraction are extra work for the numerical reader.
A different two-sample detector compares ticks separated by 10,695
and accepts a high followed by a low at the same site.

## Lean map

* [Idle exclusion](../../../Rule30/GridRevisitClockRailEightIdle.lean)
  and [seven-bit coverage](../../../Rule30/GridRevisitClockRailEightMinimal.lean)
  use packed finite checks reduced by the kernel.
* [Pulse alignment](../../../Rule30/GridRevisitClockRailEight.lean)
  and [closure](../../../Rule30/GridRevisitClockRailEightEnd.lean)
  supply the positive and negative cases.
* [Adaptive scripts](../../../Rule30/GridRevisitClockRailEightRestart.lean)
  and [the physical loader](../../../Rule30/GridRevisitClockRailCounterRestartAlarm.lean)
  prove the live test and shared exterior results.
* [Threshold and neighbor tests](../../../Rule30/GridRevisitClockRailEightCounter.lean),
  [first-hit intervals](../../../Rule30/GridRevisitClockRailEightWindow.lean)
  and [the two-sample decoder](../../../Rule30/GridRevisitClockRailPairRead.lean)
  separate the intrinsic event from the arithmetic done by an observer.

## Counter with a live parity digit

The [parity version](CLOCK_RAIL_PARITY.md) uses the same word
`01101101` at site −6 with a 44-block terminal offset. For a legal
program it [occurs iff the final value is zero](../../../Rule30/GridRevisitClockRailEightParity.lean).
For example, `python3 -m research.general.grid_revisit.grid_revisit_clock_rail_vertical parity '~' 1`
gives the first match at tick 224,539. Starting at zero instead gives
permanent silence. The [three-tick meter](CLOCK_BEAT.md) answers a
different question and always reports at completion.
