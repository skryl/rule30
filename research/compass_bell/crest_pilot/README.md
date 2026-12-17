# A fixed ordinary-tick alarm for the plan's pilot

[Trial.construction](../../../Rule30/CompassBellCrestPilot.lean) supplies
the full `Plan.Target.Construction` for the pilot `(10, 01, ε)`
with mark 2, width 2 and every finite binary input. The empty
tape stays silent. Use either `11101` at sites 13 through 17 or
`0011` at sites −2 through 1. Both detectors watch continuously.
No schedule, external readout or later change to the board is
needed for the alarm.

This uses a new finite installation. The obstructions for the
earlier Ring and Queue encodings remain in force. The pilot has
a regular mark language and does not yield universality. Its
two-bit unmarked writes move the phase modulo three, putting it
outside the [aligned family](../crest_aligned/README.md).

## Three lists of tests

[The three-pass proof](../../compass/pilot/README.md) gives a bound of three
generations. Each silent pass preserves the order and number of
ones. Let m be the length and n the number of ones. For each one
in the input, let j be its zero-based index among ones and q its
position modulo three. Form these residues modulo three.

```
a = m + 2j
b = m + 2n + 2j
```

[Trial.data](../../../Rule30/CompassBellCrestPilotTable.lean) writes three
lists in order. Each list contains one bit per initial one. The
bits are the individual tests for `q = 2`, `q+a = 2` and
`q+a+b = 2` respectively, all modulo three. The installer evaluates
these bounded arithmetic tests. It never folds their answers into
a halt decision or executes a source queue. The equivalence uses
the phase rotation theorem only until the first marked pass.

Pad the lists to M, 2M and 4M bits for `M = max(1,m)`. Install all
7M requests and a raw archive on the [Scope](../crest_scope/README.md)
board. The finite patch starts at 9 and has length
`694 + 861 (7M + m)`. The left and right periods are 143 and 2.
[Deck.direct](../../../Rule30/CompassBellCrestDeckConstruction.lean)
proves that site 17 carries each physical request at tick
`11 + 286i` up to and including the first high one. The lower alarm
first reports 29 ticks later. The proof of permanent silence
allows an infinite succession of silent generations.

A passive finite observer can recover every live padded frame.
Its d-th comparison is at tick `286 M (2^d−1)`. It reconstructs
the original word and depth by backward physical sweeps, then
evaluates d padded source passes externally. This last evaluation
is only for the passive frame readout. The detector uses none of
the observer's answers.

## Checks

```sh
lake build Rule30.CompassBellCrestPilot
python -m research compass_bell_crest_pilot 100
python -m research compass_bell_crest_pilot 110
python -m unittest discover -s tests -p test_compass_bell_crest_pilot.py
```

Both examples have 21,358 patch cells. The three reads are at ticks
0, 858 and 2,574. Gaps are shown as dashes.

| Tape | Next padded frame | Following padded frame | First marked command | First upper | First lower |
|---|---|---|---:|---:|---:|
| `100` | `10----` | `10----------` | 5 | 2,585 | 2,614 |
| `110` | `1001--` | `10----10----` | Never | Never | Never |

The first report is generated two passes after the input.
`Trial.thirdReport` checks both first times, and `Trial.silence`
proves both detectors stay dark forever on the second input.
The Python replay compares the observed signal to an independent
queue run after collecting the physical observations.
