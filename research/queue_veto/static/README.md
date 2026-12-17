# A stationary word for every Canal contact

Let the period-13 Canal medium initially fill the entire half-line
through site `b`, in any phase. Leave everything to the east arbitrary.
Watch the four fixed cells `b−10` through `b−7` on every ordinary tick.

**The word `1000` appears there if and only if `01` ever appears at
`b,b+1`.** Its first appearance is the very first change to the
background anywhere through `b−7`. It always occurs at phase 12 of
the original medium. All sites through `b−8` still match phase 12.
The detector needs no measurement of phase, time or input.

There is also an equivalent one-cell test. The first two consecutive
zeros at `b−7` end on the same tick as that first spatial `1000`.

## Delay from the first contact

| Phase of first 01 at b | Additional ticks to first 1000 |
| --- | --- |
| 0 | 12 |
| 3 | 22 |
| 5 | 20 |
| 10 | 15 or 28 |
| 11 | 14 |

Only phase 10 needs further information to predict the delay. It is
28 exactly when `b+2` is high and either `b+3` or `b+4` is high on
the first contact row. This timing rule describes the orbit. It is
never used to choose when to check the detector.

Before two consecutive zeros appear, the entire western half through
`b−7` follows the background. A high cell is immune to its eastern
neighbor for one tick. A low cell there is followed by a high on
the background, so its first deviation must create two lows.
At phase 12 the three cells to its west read `100`. The changed
four-cell word `1000` occurs in none of the 13 background phases at
this station.

## A second stationary word

Exactly **47 ticks later**, the first `0101010` appears at sites
`b−32` through `b−26`. The entire medium through `b−27` is then
in phase 7. The next three cells read `011`. If the first detector
never fires, neither does this one.

At the first report, `b−6` is high. This and the known half-line
through `b−7` suffice to force the second report. The
[boundary proof](../../../Rule30/QueueVetoReach.lean) allows every possible
continuation from `b−5` at that instant. The
[second detector](../../../Rule30/QueueVetoSecond.lean) remains silent
through the entire initial wait and the first 46 ticks of the transfer.

The [finite strip calculation](../../../Rule30/QueueVetoPair.lean) branches
over the next initial cell only where the known strip is too short.
The [phase calculation](../../../Rule30/QueueVetoPhase.lean) covers all eastern
continuations. The [timing](../../../Rule30/QueueVetoDouble.lean),
[western invariant](../../../Rule30/QueueVetoWest.lean) and
[fixed detector](../../../Rule30/QueueVetoStatic.lean) then apply to every
first contact time, including tick zero, and to infinite silence.

```sh
lake build Rule30.QueueVetoSecond
python3 -m unittest discover -s tests -p 'test_queue_veto_static.py'
```

This gives a common phase and western boundary for a downstream device.
A general queue still needs to produce the first contact on the correct
computation and to suppress every contact on all live computations.
