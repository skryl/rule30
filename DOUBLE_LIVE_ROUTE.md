# A programmable physical branch on two unary inputs

`Rule30.Double.Live.Route` has a single stationary detector for all eight
Boolean predicates of <, = and >. The enables may vary with unary depth.
The two operands enter as separate finite streams. The encoder never
asks which operand expires first or at what tick to report the answer.

## One word for all branches

Each 64-tick slot carries two raw beads B and C. Site 0 goes low on tick
57 for a B bead and on tick 59 for a C bead. The left half of the initial
row encodes these input pulses using the common Live construction. The
right half is arbitrary. Each finite job uses the same alternating left
tail and blank right tail.

`Route.event` in `DoubleLiveRouteGate.lean`
proves that the literal 129-site word on sites −126 through 2 occurs
exactly on tick 59 of slots starting the sequence **11, 00, 1\***. The
last C bead is immaterial. The decisive sites are −126, −64, −62, 0 and
2. All intervening cells of the word are proved, and all other physical
ticks are excluded. `read_at` recovers these five input beads
simultaneously at the start of the slot from sites −57, −59, −121, −123
and −185.

Let X and X′ denote the current and next beads of the inclusive unary
word of length x+1. Define Y and Y′ independently from y. At depth n the
program supplies three bits L, E, G. Multiplication by X simply ends
the program stream when the X word ends.

| Test | Original B | Original C | Switched B | Switched C |
|---|---|---|---|---|
| < | X X′ XL | Y′ 0 Y | XL X′ X | Y′ 0 0 |
| = | X X′ XE | Y Y′ Y | XE X′ X | Y Y′ 0 |
| > | X′ 0 XG | Y Y′ Y | XG 0 X′ | Y Y′ 0 |

Each row of the table uses three successive pairs. Both layouts
therefore consume 576 ticks per unary depth. `frame` and
`Switched.same` exclude the six possible misaligned starts in each
depth, including a start that crosses into the next depth. Both
`report` theorems give the same complete firing set.

* If x < y, the only candidate is tick 576x + 59 and it fires iff L at x.
* If x = y, the only candidate is tick 576x + 251 and it fires iff E at x.
* If x > y, the only candidate is tick 576y + 443 and it fires iff G at y.

These dates are consequences of the dynamics. Both B encoders take
only x and the program. Both C encoders take only y. The common job
length 9(x+y+1) is used for blank padding.

## A one-cell write changes the entire continuation

In the switched layout site 1 holds the enable one tick before its test.
`Switched.reprogram` proves that setting this single cell to v produces
the **entire row** of the run with the corresponding table entry at this
depth replaced by v. It applies even at an unsuccessful test and to every
common initial right exterior. At phase 58 the nonpositive sites depend
only on later levels, which are identical in the two runs. The changed
phase-57 pulse has reached site 1 but cannot yet have reached site 2.

One tick later site 2 carries the inverted written bit. At the selected
comparison `Switched.steer` proves that the resulting orbit fires exactly
one tick after the edit iff v is true. No later alarms can occur, and
`Switched.report` excludes all earlier hits on the unedited approach.
The intervention is a counterfactual test of physical influence. The
ordinary programmed run needs no edits.

This gives an exact guarded exit on a shared countdown. The program
entries still come from the input. These results alone do not return
the exit to a new independent comparison on updated registers.

## Reading finite control from the row

The switched layout leaves the C bead at slot 9n+5 completely free.
`Clock.free` proves that arbitrary values there cannot introduce or
erase a match. `DoubleLiveRoutePhase.lean` uses this space for a local
phase label. For m+1 states, each record occupies m+5 depths. A pair
of ones marks its start and a single isolated one records the phase
at the start of the preceding record.

`Clock.phase_at` recovers the current phase from the next complete
record and the transition table. It works for merging transitions as
well as cycles. `Clock.phase_local` proves that only the present row
from site −(1152(m+5)+379) through 0 matters. This bound is independent
of both registers. Extending the C stream by two records suffices.
The marker carries finite control and never carries the outcome of
comparing the registers.

## Verification

```sh
lake build Rule30.DoubleLiveRoutePhase
python3 -m unittest discover -s tests -p 'test_double_live_route*.py'
```

`double_live_route.py` imports the same literal detector as
`two_program.py`. Its replay checks every tick of an uninterrupted
Rule 30 cone. Tests cover all eight truth tables, both directions of
the edit, and the entire possible support of the row difference when
each of nine individual program bits is changed.
