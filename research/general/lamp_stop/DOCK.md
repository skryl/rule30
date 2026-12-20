# A stationary alarm after a mixed program

A [serial subtraction program](BORROW.md) can send its final register
to a fixed 193-site detector starting at site −194. From tick zero
the observer checks just that word at that position. The detector
fires once if the last bit is high, and never if it is low. The
[Lean theorem](../../../Rule30/LampStopBorrowDockBoard.lean) includes
both the full early history and all later ticks.

The installation knows the program duration. It is independent of
the initial control bit. Detecting a previously unscheduled stop
during an arbitrarily long computation is a different question.

## Coupling a moving bit to the receiver

The program's last pair has the form (0,g). Call its tick T and
let d = T+1. The stationary [receiver](../../../Rule30/GridRevisitPhaseInfluence.lean)
expects a prescribed row to the west of its port P at tick d.
Let a be its required bit at P−1. The final diagonal sends the
pair (NOT a,1). The next state is exactly (a,NOT g), with NOT g at P.
A following inversion in the existing receiver makes the alarm
positive for g.

The [temporal input](../../../Rule30/LampStopBorrowDock.lean) after
this adapter is the receiver row's own diagonal through P−2.
Diagonal injectivity forces every remaining western site to match
the receiver, regardless of g. The inverse [checkerboard lemma](../../../Rule30/LampStopBorrowDockWest.lean)
makes all sufficiently western initial sites common. All sites east
of the initial control may be fixed to zero. Thus this construction
uses two fixed periodic backgrounds. It neither intervenes during
the run nor calculates any subtraction result during initialization.

The [live-cut theorem](../../../Rule30/LampStopBorrowDockPlan.lean)
also handles diagnostic comparisons. A one-cell replacement of the
control before any instruction switches the whole remaining
computation to that control, including the stationary detector.
Twelve Boolean gates also allow replacing a single independent
literal site. The following example exercises both changes.

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_dock 000 7:1 0000
python3 -m research.general.lamp_stop.borrow_dock 000 7:1 0000 --flip-control 1
python3 -m research.general.lamp_stop.borrow_dock 000 7:1 0000 --flip-literal 1
python3 -m unittest tests.python.general.test_lamp_stop_borrow_dock
lake build Rule30.LampStopBorrowDockWake
```

The unmodified input underflows the first word, so its NAND clears
the second decrement. Either diagnostic change enables that decrement,
whose zero operand underflows. Both altered runs report at tick 13,651.
The [native replay](borrow_dock.py) checks every tick through one
tick beyond the expected report. The no-later-firing result is proved.

## Starting from the delayed wake

The [wake version](../../../Rule30/LampStopBorrowDockWake.lean)
starts its program from the computed bit of the
[delayed source](../../../Rule30/GridRevisitPhaseForkWakeSubtractStream.lean).
At request index k the contact tick is 55,332 + 36,720 k. Add that
to T before sizing the receiver. Holding k fixed, the two command
values use identical material west of the release. The same
stationary detector works across all k. Changing k can change
the initial receiver and arrival geometry.

For the program above and k = 0 the two AVX-512 runs shared one
17,220,714-bit terminal strip. Control 1 gave register values
1, 1, 0, 0 and no match in the three ticks around 4,207,803.
Control 0 gave 0, 0, 1, 1 and matched at 4,207,803 alone.
These large replays used `--near` to sample those three ticks.
The proof covers every tick.

The separate [moving detector](DRUM.md) trades this stationary
receiver for an indefinitely repeated result on a moving ray. The
two constructions use different continuations after the same
arithmetic program.
