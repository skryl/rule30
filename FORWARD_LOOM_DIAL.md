# One rate for many inputs and generated-write diagnostics

Import `Rule30.ForwardLoomDialSimulation`. The general rate
construction is in `Rule30.ForwardLoom.Dial`. The sparse-tag
application is in `Rule30.SparseTag.Ratio.Dial`.

## Genuine inputs and stationary detection

Let u = n+1 and N = 56u+28. Write U, D and E for the same 14-bit
input frames as in Ratio. Use **one layout for the entire length**.

| Input in frames | Number at this length | Stationary reports |
| --- | --- | --- |
| U^(3u) D U^u E | 1 | Exactly one |
| U^m D U^m (DD)^(2u−m) E, 0 ≤ m ≤ 2u | 2u+1 | None, at all ticks |

The extra D pairs preserve the balanced record. Each negative source
runs forever without a mark. The case m = 2u includes the earlier
nonregularity witness. No regular language separates the classes
even on all scales divisible by a fixed power of two.

The one positive release occurs at the first generated mark after
the full Ratio descent. At this launch the literal high Queue head
is the receiver pin. Flipping that single cell vetoes the alarm.
`firstMark`, `correct`, `inseparable` and `initialized` give the
physical contact, language theorem and positive-duration simulation.
The detector is the fixed Scale word on sites −64 through 0.

## Independent tests of earlier generated heads

There are u distinguished writers. Index them by 0 ≤ m < u. Put
i = N+14m+7 and j = 28(m+1). The first generated pass consumes a
one at phase seven at command i. This writes a fresh U. Compare the
genuine positive trajectory with a diagnostic initial row indexed
by i. No edits occur during either run.

* The fixed reader has E = 0. It sees the same complete initial
  input on both rows. Every earlier local head and selected
  neighbor agree between the two trajectories at **all ticks**.
* From command j through i the reader sees the same phase,
  address, tape length and tape contents except for one bit. It
  is the leading one of a generated U in the first orbit and a
  zero in the diagnostic. It starts i−j positions from the head
  and moves one place nearer at every command. There are at least
  42u steps in this interval. Both rows have the same literal
  program table and the same unique positive raw waits up to i.
* At command i the complete surviving tapes agree. The two
  literal heads are opposite. The true orbit writes another U.
  The stationary detector stays dark forever on the diagnostic
  trajectory. This holds for each writer separately under the
  same length calibration.

`width`, `sourceWriter`, `witnesses`, `opposite`, `interval`,
`complete`, `both`, `stored` and `simultaneous` are the main checks.
The fixed reader compares complete parse candidates through
precision 3I+1, where I is the positive first-mark index. Both
actual candidate tapes throughout the stated interval fit.

**The diagnostic is a clock fault.** It is a shift of the initial
age by −2^(3i+1) modulo 2^(3I+4), implemented as an addition of
2^(3I+4)−2^(3i+1). It can change many physical cells at and below
the chosen head ray. The two halves agree strictly above this ray.
Before the interval, at command 14(2m+1), the ordinary empty
record test for the original tape fails in the diagnostic
(`disrupted`). Thus the common initial parse does not certify a
second legal run from the same word. The actual one-cell veto is
at the final release. The calculation does not show that a
one-site edit at an earlier writer vetoes it. The moving reader
and its schedule remain external.

## How one rate suffices

Let J = 3I+1, A be the positive first-mark launch rank and
a = A−launch(0, positive input). An off-schedule trial specifies
a date d, its exact dyadic order h, and a target bit. The order
means that d is 2^h times an odd integer. For h+4 ≤ J, adding
2^(J−h) to the multiplier toggles the bit on tap J at date d.
It leaves every previously treated date of greater order intact.
The multiplier always stays congruent to 1 modulo 16, so the
Glass local outputs at legal launches remain calibrated. Theorem
`ForwardLoom.Dial.sound` proves this for arbitrary distinct
feasible orders and either requested bit.

Start the multiplier at one. In decreasing order, request zero
on the following fixed reference dates.

* A balanced input with arm m has date launch(0, input)+a of
  order 42m+4.
* For every N < i < I−1, the date A+2^(3I+4)−2^(3i+1)
  has order 3i+1. All these orders exceed the balanced orders.
  The setup enumerates this whole range without reading any
  actual generated bit or wait.

The resulting M is constant across the length. The installer
uses the raw input launch rank with that strobe rate. This is
a calibration against an explicit list of reference requests.
It does not autonomously discover arbitrary future launch dates
or solve cyclic tag halting in general.

The release is at T = 2^28·M·a. The reserve equals T. The script
contains T protective test pairs followed by one high test.
The report is at T + stop(script,T) + 1224. `allTimesAt` gives
the exact detector history, including for the fault trajectories.
`lowerSame` and `releaseAll` prove that all releases agree below
the pin and that arbitrary higher data cannot affect this result.
The earlier inverse uses preceding boundary data and permits
a dummy release row by `fixed`.

`forward_loom_dial.py` supplies the finite request list and a
rate solver for small physical examples. Tests include all 64
truth tables on six orders and checks of the sparse generated
intervals. The full sparse layout is too large for a direct
simulation. The unbounded results are kernel proofs.
