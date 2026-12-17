# A stationary Bell for a control generated on the literal tape

Choose any positive round number k. Read **000000 at sites −14
through −9 on every tick**. The first occurrence is at tick
5529 + 620k exactly when the [period-67 field](../crest_tempo_field/README.md)
has a one at site 1 − k after 8k ticks. On a zero the detector is
silent forever.

[Exit.correct](../../../Rule30/CompassBellCrestTempoFieldBell.lean)
proves this for every finite binary input. Both rows evolve by
ordinary Rule 30. The installation prepends the same word of
22923 + 2571k cells to **every** input, places the unchanged input
at site 853 + 91k and leaves a blank right tail. The left tail
alternates. No result or command from the field is supplied.
The experiment selects one round by its initial geometry. It
gives no unbounded search for a marked tag step.

## How the field reaches Bell

The word ends in the nine-cell packet `010110001`. For eight ticks
the two lowest surviving cells of this packet provide the pairs
2, 1, 2, 1, 2, 1, 2 and finally either 1 or 3 in little-endian
order. On the final tick the lower one masks the upper cell in
the OR of Rule 30. Thus the western preimage of a target prefix
is identical for both pulse values. [Exit](../../../Rule30/CompassBellCrestTempoFieldExit.lean)
proves this directly for the half-line inverse.

[Wire](../../../Rule30/CompassBellCrestTempoFieldWire.lean) applies the
construction k times. At tick 8d for every d through k,
`Exit.follows` identifies every cell from site 853 + 91k − d
eastward with the corresponding part of the original field from
−d eastward. The final guard is zero for all tapes. It completes
the receiver already installed to the west, with the next cell
carrying the actual control. The receiver excludes early and
spurious reports.

## Which data can affect the detector

[Effect](../../../Rule30/CompassBellCrestTempoFieldEffect.lean) gives two
independent diagnostics. Let j = 854 + 90k.

* For k at least two, flip the last pulse at site j − 1 on tick
  8k − 1. This reverses whether the detector ever fires.
* For k at least three, flip the preceding pulse at j on tick
  8k − 9. On the next tick **only** j + 1 has changed.
  Among sites j + 2, j + 3 and j + 4, at least one has changed
  its ability to reverse whether the detector ever fires.
  Test each site using a separate copy on that next tick.

For example, on `0000001` with k = 3, the three controls are
`111` and the first report is at 7389. Sites j + 3 and j + 4
each reverse that answer. After the preceding pulse is changed,
none of the three data sites can reverse it.

```sh
python3 -m research compass_bell_crest_tempo_field_bell 0000001 --rounds 3 --diagnostic
python3 -m research compass_bell_crest_tempo_field_bell 1010101 --rounds 5 --diagnostic
```

The replay checks both physical orbits and all detector ticks
through the report date plus twelve. On a miss it checks the
alternating strip used in the permanent silence proof.
