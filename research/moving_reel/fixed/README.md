# An exact column alarm for two layers of Rule 110

Five letters feed two layers of Rule 110 gates. Rule 30 does the work,
stores the answer and signals a zero exactly once at site **−48,520**.
All other inputs, delays and ticks use the same detector. No turn
counter or tape tracking is needed.

Let `R` be the Rule 110 local function. For every input `ABCDE` and
delay parameter `n ≥ 0`, the proved equivalence is

```
the 110,256-bit word starts at tick t on site −48,520
    iff
t = 210,344 + 13,270 n   and   R(R(A,B,C), R(B,C,D), R(C,D,E)) = 0.
```

The observer can report a match after the last sample, 110,255 ticks
after the start. Every tick is a possible start, including the entire
initialization. The loader determines the release time. The result of
a real gate determines whether any report occurs. This is a finite
two-layer calculation with adjustable storage time. A general halt test
for an unbounded computation remains open.

## One live input site

Change only site 6 from zero to one, leaving every program cell intact.
[Contrast](../../../Rule30/MovingReelContrast.lean) proves these outcomes for all
delays. Both runs are ordinary, uninterrupted Rule 30 evolution.

| Input | Site −1 at tick 11 | Generated triple at 103,081 | Site −47,578 at 103,095 | Report |
|---|---|---|---|---|
| `01101` | 1 | `111` | 0 | Once |
| `11101` | 0 | `011` | 1 | Never |

[Prime](../../../Rule30/MovingReelPrime.lean) connects the
[generated triple](../loop/README.md) to the
[stationary register](../station/README.md). The physical sites
−47,572 through −47,570 hold `H, !G, !F` for the three neighboring
answers `F G H`. The five letters enter the initial circuit with the
last four also used in the western program. The first letter appears
only at site 6.

## Why there is no initialization exception

[Delay](../../../Rule30/MovingReelDelay.lean) uses four maps on the stationary
register. The first `8+n` turns retain the result in two silent states.
One release and eight copies produce nine marked launches for zero,
or none for one. [Witness](../../../Rule30/MovingReelWitness.lean) proves that
the full column between launches is independent of the free eastern
tail. This supplies a single contiguous
[reference word](../../../Rule30/MovingReelSignature.lean), with no wildcards.

The first and last 4,096-bit portions of this word each contain a
synchronized missing high. They are 106,160 ticks apart. A match
starting before setup finishes at 103,081 would put the second
missing high within the guaranteed silent turns. After setup, both
portions can match together only at the first of the nine launches.

The [finite controller](../../../Rule30/MovingReelCutoff.lean) ends at tick
`T = 103,081 + 13,270 (17+n)`. A stationary alternating wall fixes
the sensor high forever. The reference word ends in a low, ruling
out any match overlapping the wall. [Wall](../../../Rule30/MovingReelWall.lean)
also proves a fixed western field with ones at even sites through
`−48,520 − 5T` and a blank eastern field from site 57. The
[combined proof](../../../Rule30/MovingReelFixed.lean) covers every start time.

## Rewriting the generated answer

On the two inputs above, the generated answer is recopied to site
−47,572 at the beginning of every turn from 1 through `8+n`.
Each such turn evaluates `R(0,0,answer)` and emits the same bit
14 ticks later at −47,578. [Stored](../../../Rule30/MovingReelStored.lean)
proves both physical observations for every storage turn.

A **diagnostic** rerun flips only site −47,572 at the start of any
one of those turns. Every other cell, including all control cells,
stays unchanged. From that point ordinary Rule 30 gives exactly the
opposite result. A report is suppressed on `01101` and created on
`11101`, even if the change occurs on the last possible turn.

[Match](../../../Rule30/MovingReelMatch.lean), [Flip](../../../Rule30/MovingReelFlip.lean)
and [Switch](../../../Rule30/MovingReelSwitch.lean) prove the full detector
equivalence for these diagnostic trajectories. For arbitrary `b,w ≥ 0`,
set `n = b+w` and change turn `1+b`. The start of the possible
report is then `13,270 (7+w)+1,103` ticks later. Both the time before
the change and the time after it can therefore grow independently.
This tests a **single reused bit**. The ordinary orbits above perform
no interventions.

## Replay

```sh
lake build Rule30.MovingReelSwitch
make orbit_fast preload_fast
python3 -m research moving_reel_fixed
python3 -m research moving_reel_fixed --delay 1 --cone
python3 -m research moving_reel_switch --delay 1 --turn 7 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_fixed.py'
python3 -m unittest discover -s tests -p 'test_moving_reel_switch.py'
```

[The replay](moving_reel_fixed.py) compiles the alarm word separately,
checks the actual generated cells, and searches the whole observed
column. The default loads the full finite patch. With `--cone` it builds
only the part that can affect the samples through wall formation.
Both full native runs at `n = 0` used a western radius of 1,691,875
sites and reproduced the two results above. The infinite quiet tail
follows from the proof.
