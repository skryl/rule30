# Two selective hops through stationary sites

Three sites seven cells apart participate in an unedited Rule 30 run.
Two inputs at sites 19 and 20 produce a low at site 16 on tick 4 if
either input is high. Of those three positive cases, **only 01 reaches
site 9 on tick 36 and site 2 on tick 80**. The same detector as
[Picket](../steer_picket/README.md) checks for 101 at site 0 on
every ordinary tick. It stays silent forever in the other three cases.

| Inputs | Site 16 at tick 4 | Site 9 at tick 36 | First 101 at site 0 | With site 9 inverted on tick 36 |
|---|---:|---:|---|---|
| 00 | 1 | 1 | Never | Tick 68 |
| 01 | 0 | 0 | Tick 80 | Never |
| 10 | 0 | 1 | Never | Tick 84 |
| 11 | 0 | 1 | Never | Tick 84 |

All four inputs have the same two fixed stations farther west. The
eastern continuation from site 33 is completely arbitrary. The
downstream detector reads one column. No check of the input bits,
tick number or intermediate readings is needed to recognize a hit.

The shared low at site 16 does not by itself determine reception.
The whole initial row evolves, and the three inputs produce different
surrounding cells. The last column isolates site 9 at its actual
contact time by changing exactly that one site on a diagnostic copy.

## Installation and observations

Use the same period-seven western field as Picket. At each negative
site write zero if its residue modulo seven is 1 and one otherwise.
The first 33 nonnegative sites have the following packed value, with
site 0 in the low bit.

```python
0x12e17efd | (a << 19) | (b << 20)
```

Visits occur every four ticks. Before tick 36, all visits see site 9
high. On each rejected branch that continues forever. On the accepted
branch the first low visit at site 2 is tick 80. Site 0 has repeated
1001 until then, and reads 101 on ticks 80 through 82.

## Does a missed signal disable the receiver?

On any rejected branch, wait **any number of visits** from
the original contact, with the chosen visit number n at least 9.
Invert site 9 on tick `4n` in a comparison run. The first report starts
32 ticks later when n is odd for input 00 or even for inputs 10 and 11.
It starts 48 ticks later in the opposite phase. This also covers
windows crossing the edit time. The unedited run generates no such
late inversion.

A separate installation tests the first hop directly. Load
`0x1487efd` or `0x1497efd` into the first 26 sites. These rows differ
only at site 16, with a common arbitrary tail. A low there gives a
first low at site 9 on tick 32 and at site 2 on tick 76. A high there
leaves the detector silent forever. Inverting site 9 on tick 32
suppresses the first report or creates one at tick 64, respectively.

## Verification

[Live](../../../Rule30/QuickLibrarySteerPicketCascadeLive.lean) verifies the
generated first pulse. [Transfer](../../../Rule30/QuickLibrarySteerPicketCascadeTransfer.lean)
proves reception, rejection, timing and all-time silence.
[Compare](../../../Rule30/QuickLibrarySteerPicketCascadeCompare.lean) covers
the single-site interventions after arbitrary waits.
[Twin](../../../Rule30/QuickLibrarySteerPicketCascadeTwin.lean) verifies the
separate pair isolating site 16. Both constructions use a
[checked prefix table](../../../Rule30/QuickLibrarySteerPicketCascadeTable.lean)
and its [iteration proof](../../../Rule30/QuickLibrarySteerPicketCascadeRoute.lean).

```sh
python -m research quick_library_steer_picket_cascade 0 1
python -m research quick_library_steer_picket_cascade 0 1 --flip-visit 9
python -m research quick_library_steer_picket_cascade 1 1 --flip-visit 1001
python -m research quick_library_steer_picket_cascade 0
python -m unittest discover -s tests -p test_quick_library_steer_picket_cascade.py
lake build Rule30.QuickLibrarySteerPicketCascadeTwin
```

The replay returns the backend, the readings at sites 16 and 9 before
any change to those sites, and the first observed report date.
The proof covers arbitrarily long diagnostic waits. Closing the
remaining gap requires a source that actually induces a late arrival
on the same unedited orbit, and a way to transmit across unboundedly
many stations.
