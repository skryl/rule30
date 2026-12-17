# Two independent source bits select a recurring triple

A fixed eight-appendant [Latch](../../../Rule30/DoubleRelayBobbinTrackLatch.lean)
with payload `110` computes NOR on two retained letters. The two inputs
may be arbitrarily far apart. All four queues remain productive. Exactly
one enters the singleton and produces repeated 40-command triples.
A fixed spatial `01` at sites 0 and 1 reports precisely that case.

The receiver has **one prepared opportunity**. The choice of cycle,
clock rate, listening time and layout depends only on two integers h
and n. No one watches the moving queue to decide when to trigger it.
The preparation can be extraordinarily large.

## The actual source computation

Take R = 2^h and a word of 11R zero letters. Put x and y at zero-based
positions 2R and 10R. The physical input queue has 88R bits using
`10000000` for a zero and `01000000` for a one. After h halving sweeps
and J = 440(R−1) commands these two letters survive at positions 2 and
10 of the eleven-letter word. The following dates are relative to J.

| x | y | First boundary used in the proof | State at that boundary | Repeating period | Head at K | Queue length at K |
|---|---|---:|---|---:|---:|---:|
| 0 | 0 | 440 | phase 0, `0` | 40 | 1 | 10 |
| 0 | 1 | 532 | phase 4, `001100` | 168 | 0 | 74 |
| 1 | 0 | 364 | phase 4, `011000` | 168 | 0 | 74 |
| 1 | 1 | 1052 | phase 4, `011000` | 168 | 0 | 82 |

The boundary words in the table use the eight-bit record encoding.
K = J + 1170 + 840n is a command index in the ordinary cyclic tag
execution. On 00 it is the middle high of a triple at K−10, K and
K+10, preceded by 18+21n complete triples after the singleton boundary.
The [cycle proof](../../../Rule30/CopperQuartetCycles.lean) excludes even a
transient triple on all three other branches.

## Why a common stationary contact works

The physical binary queue uses an age coordinate. Changing x adds
U = 2^(16R+1) to the input age and changing y adds V = 2^(80R+1).
The [input proof](../../../Rule30/CopperQuartetInputs.lean) gives different
easternmost changing sites for these two substitutions. All four
initial finite patches are distinct. The patches need not differ by
just one cell or consist of disjoint masks.

At rank K+1 the reference tap f reverses after D = 2^(K+1) units
of age. This alone guarantees a nonlinear four-entry truth table.
[Two bisections](../../../Rule30/CopperQuartetGrid.lean) find a square with
corners at t, t+U, t+V, t+U+V whose four bits have odd parity.
The first bisects the difference at spacing D/2 to obtain an edge
of width U. The second bisects the difference at spacing U to obtain
an edge of width V. Monotonicity is unnecessary.

[An odd rate](../../../Rule30/CopperQuartetStride.lean) makes that square
[read NOR](../../../Rule30/CopperQuartetTable.lean). Reversing both axes uses
rate −1 modulo 2D. Adding D/U to the rate reverses just the two
entries with x high. Adding D to the origin complements all entries.
All choices come from the fixed reference, before x and y are supplied.

The [same rate](../../../Rule30/CopperQuartetRail.lean) preserves the moving
queue program and all tap positions. A common shift restores the
literal polarity of every raw head through K. The synthetic word
inside the adapter only specifies the initial age for an existing
board constructor. The parsed initial tape is exactly the original
88R-bit queue. The simulation and unique next move hold forever.

## Two available placements

Let S denote the odd rate times 2^K. The contact is at the first
calibrated age on or after a chosen reserve, less than 4·2^K units
later. Physical ticks multiply those units by the common base period.

* With reserve 4096S the active plate receives during the actual
  middle-high command and the stationary signal first arrives during
  the third-high command. All earlier complete singleton triples are
  missed. On the other branches the selected command can still lie
  in the future at contact.
* With reserve 2^100 S all four launches precede the common contact.
  Each genuine head and the later contact lie on the same right-moving
  rank. This placement has no simultaneous command guarantee.

For either placement all four runs agree at every site at or west of
41 through the tick following contact. For contact at physical tick T,
the first stationary report on 00 occurs at 259T+331. There is no
report at any time on the other three inputs. The
[autonomous theorem](../../../Rule30/CopperQuartetResult.lean) uses Rule 30
alone after installation. Its one report characterizes the existence
of the recurring triple in this family. It does not report every
cycle or handle an unknown first recurrence in a general run.

Two [diagnostics](../../../Rule30/CopperQuartetVeto.lean) are separate from
the ordinary execution. Flipping the genuine launch site invalidates
every parse with its original head. If contact is still ahead, that
flip reverses the later contact bit but may damage the receiver.
Flipping the contact bit alone on the intact plate reverses the
entire subsequent stationary verdict.

## Checks

```sh
lake build Rule30.CopperQuartetResult
python3 -m unittest discover -s tests -p test_copper_quartet.py
```

[The replay](copper_quartet.py) uses unmodified source steps. The
tests also exhaust small abstract antiperiodic traces, calibrate
small moving Rule 30 taps and evolve short cones from contact.
The arbitrary widths, full installations and permanent silence
are proved in Lean.
