# Keep a pulse in flight during a zero test

The stationary [contact receiver](METER_OVERFLOW_STATION.md) can
process a zero test while the positive branch still carries an exact
unbounded remainder in the time of a future pulse. There are two
different ways to use this fact.

## One stationary program, with a remaining count

Let the source supply a nonnegative count `C`. Closing the signed
program with a fixed reset of the payload makes the contact high
exactly for `C = 0`. Use this bit as the incoming borrow when
subtracting two equal unsigned words of width `w`. Every digit
passes the borrow along, and the final READ reports the same bit.

Choose a digit `i < w`. The pulse delay per unit is
`96 × (10 + 12i)` ticks. Times below are measured from the contact.

| Time | Event |
|---:|---|
| 0 | Site 7 carries the zero test |
| 97 | Site −19 starts the subtraction |
| 815 + 1,152i | Site −10 holds the generated control for digit i |
| 816 + 1,152i | When C is positive, the pending count is exactly C − 1 |
| 193 + 1,152w | The stationary 28-cell detector reports iff C = 0 |

The all-time detector theorem includes the initial history of the
guarded installation and excludes every other hit. The remaining
count is still a physical pulse input. At the stated age `s`, a
24-cell word is present from site `176+s` every 12 ticks, advancing
one cell per tick. After a further `96 × (10 + 12i) × (C−1)` ticks the
16-site pulse itself appears 24 positions farther east than the word.

Toggle site −10 at the control tick in a diagnostic copy. This reverses
the final report while leaving the entire positive remainder intact.
That is a one-way connection. The subtraction currently has no way to
change the time of that pulse.

[Residual.generated](../../../Rule30/LampStopBorrowToggleContactGuardCount.lean)
proves both effects from the signed source, and
[Residual.waiting](../../../Rule30/LampStopBorrowToggleContactGuard.lean)
gives the residual pulse at earlier cuts.

### Replay the contact and the pulse

These short replays use identical 20-cell pads to supply the delay
directly. They skip the signed computation and its longer initial
guard. The runner checks the stationary detector over a finite
interval and checks every 12-tick seam until the pulse.

```sh
python -m research.general.lamp_stop.meter_residual 0 1
python -m research.general.lamp_stop.meter_residual 4 1
python -m research.general.lamp_stop.meter_residual 4 1 --edit
```

For the default subtraction of 5 from 5, the contact is at tick 144.
The first run reports at 3,793. The second stays silent with three
units remaining. The third reports at 3,793 and retains those same
three units.

## Reuse a controller prefix during a count

A much sparser encoding restores an arbitrary finite length `N` of
the controller at each visit. A 96-tick interval repeats the same
eastern drive. In the moving frame the rightmost cell is updated by
XOR with a known bit, so two intervals suffice to return it. Once
that cell returns, doubling suffices for the next. The 49 receiver
cells and N controller cells therefore recur after a spacing of

```text
P = 96 × 2^(49 + N)
```

At visit k the contact is at site `7 + Pk`, at tick `r + Pk` for
the initial contact date r. For zero payload the bit is high
exactly at visit `k=C`. Every visit executes the same program
prefix with that freshly generated input. At every relative time
`t` satisfying `t + 43 ≤ N`, the translated READ detector has exactly
the behavior of the original program. For repeated READ, `N ≥ 236`
suffices to report the last visit at age 193.

A diagnostic change to a single earlier contact reverses subsequent
test outcomes at every visit through exhaustion. No subsequent
intervention is necessary. These are translated windows, with the
detector positions moving by P sites per visit. Only the first
stationary controller has an all-time alarm theorem. The exponential
spacing is a sufficient proof bound and is far too large for direct
simulation at N = 236. The [seven-cell circuit](METER_OCTET.md) has
a much shorter verified 12,288-tick spacing.

See [Stride.loaded](../../../Rule30/LampStopBorrowToggleContactStrideBoard.lean)
for the installation and [Rig.reports, Rig.trigger and Rig.redirect](../../../Rule30/LampStopBorrowToggleContactStrideRun.lean)
for the complete window, final-visit signal and causal change.
