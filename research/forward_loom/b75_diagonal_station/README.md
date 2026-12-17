# One shared input pin at site 34

[Diagonal](../b75_diagonal/README.md) exposes a different internal
cell for each live state. A new installation makes all three choices
depend on **the same initial cell at x = 34**. All sites from 28 onward
are identical across the three waiting states. Each of those states
also uses exactly the same western control. Changing only site 34
controls the data bit returned to the stationary register.

Lean checks the six physical cones, including every initially
unconstrained site. The input can be placed once without knowing which
of the three live states will receive it. An autonomous writer that
restores the required pattern at later visits is still missing.

## Initial row

All integers are stored with bit zero at the lowest site.

| Sites | Initial contents |
| --- | --- |
| Below 0 | The same installed western program |
| 0 through 27 | First 28 bits of label 5, 6 or 9 |
| 28 through 33 | 36, the bits `001001` in spatial order |
| 34 | The input bit |
| 35 through 13,242 | 496 followed by zeros |
| 13,243 and above | Arbitrary |

The literal cell at site 17 copies the input at tick 13,577.
At tick 13,578 it is high, confirming that this turn began in a
listening state. At tick 1,048,576 the state returns to site zero with
the result of the programmed transition. The proof covers every
transition table accepted by Diagonal, including the standard and
phase-23 hold variants.

| Waiting state | Internal sample tick | Sample site | Labels for input 0 and 1 |
| --- | --- | --- | --- |
| 0 | 12,974 | 202 | 12 and 10 |
| 1 | 12,996 | 224 | 13 and 6 |
| 2 | 13,007 | 235 | 14 and 8 |

## What is proved

* [Seed](../../../Rule30/ForwardLoomB75DiagonalSeed.lean) reduces the exact input
  cone to the known period-101 strip, a launch key and the eastern input.
  [Shared](../../../Rule30/ForwardLoomB75DiagonalShared.lean) checks each of the
  six cases in Lean's kernel with packed ordinary Rule 30 evolution.
* [Common](../../../Rule30/ForwardLoomB75DiagonalCommon.lean) proves the one-turn
  transfer and its conditional iteration. If the fixed cells on both
  sides of site 34 are present at each listening turn, the alarm
  recognizes the actual site-34 bit stream.
* [Station](../../../Rule30/ForwardLoomB75DiagonalStation.lean) constructs both
  input rows with any common eastern continuation, proves that they
  differ only at site 34 and verifies the resulting turn.
* [Evidence](../../../Rule30/ForwardLoomB75DiagonalEvidence.lean) and
  [Pin](../../../Rule30/ForwardLoomB75DiagonalPin.lean) independently verify
  the earlier site-40 demonstration with the 535 and 663 patches.

The common site-34 guard is a sufficient condition. The proof makes
no minimality claim. The first turn has a complete installation.
For later turns we need a source supplying a fresh bit while either
restoring this guard or exploiting a less restrictive input condition.
There is no automatic transfer from the moving Queue.

```sh
make orbit_fast preload_fast
python -m research forward_loom_b75_diagonal_station
python -m unittest discover -s tests -p test_forward_loom_b75_diagonal_station.py
```
