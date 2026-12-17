# Dyad · two independent records, one detector

A single horizontal pattern reports either, both or neither of two
regenerated data highs. It fires at most twice on any of the four
ordinary Rule 30 runs. Lean verifies **all** ticks including those
after the last report.

| Input `ab` | After one record | After two | After four | All ticks with the detector word |
| --- | --- | --- | --- | --- |
| 00 | 01 | 11 | 00 | 966, 7515 |
| 01 | 11 | 10 | 01 | 1235 |
| 10 | 00 | 01 | 10 | 4787 |
| 11 | 10 | 00 | 11 | none |

## A fixed program

Encode each independent record `b` as the two symbols `b,!b`.
The cyclic tag appendants are `01` and `10`. A zero record `01`
appends only at the second command and gives `10`. A one record
`10` appends only at the first and gives `01`. Two commands
therefore take `b :: w` to `w ++ [!b]`.

For every nonempty finite list of n independent bits, the same
program inverts all records after 2n commands, restores them after
4n, and stays live indefinitely. The generic installation stores
those n input bits at sites 42 through 41+n and places the header
above them. The proof of arbitrary-length rotation uses the calibrated
Queue reader. In particular its starting age and the choice of moving
taps matter. The count of records stays constant.

## The two-record physical installation

Use the 137-periodic left tail from Flare Retry, zero right tail,
and this integer in increasing bit order at sites 0 through 101.

```
z = 0xdd0d077ba098970 | (a << 53) | (b << 50)
patch = 0xe0aa9c7f2a | (z << 42)
```

Changing `a` flips only site 95. Changing `b` flips only 92.
The header stays fixed. At the following command boundaries, the
lead rails on the Queue rays are literal Rule 30 data cells. A
ray with tap `j` occupies site `j+t` at tick `t`.

| Commands | Tick | Lead rails | Values |
| --- | --- | --- | --- |
| 0 | 0 | 1, 3 | a, b |
| 2 | 266 + 68a | 3, 5 | b, !a |
| 4 | 1330 + 68a + 272b | 5, 7 | !a, !b |
| 8 | 28050 − 1020a − 4080b | 9, 11 | a, b |

The rail numbers index the Queue taps. Their exact positions are
proved in [Contact](../../../Rule30/WatchHeadCanalDyadContact.lean).
For each regenerated high on rail 5 or 7 the previous tick on
that same ray is low. The two initial records and two generated
highs are distinguishable on the **same** orbit.

The detector looks for `101000100011111` in increasing order at
sites **749 through 763**, continuously. Neither time nor taps enter
its definition. A report before 1330 means the first output was high,
a later report means the second was high. The first report completes
before the second record has been regenerated. The raw detector
implements eventual NAND on the two input bits.

## Does each high matter?

Suppress only an actual high in a fresh diagnostic run. These are
counterfactual tests, never updates to the ordinary run.

| Input | Cells lowered, as (tick, site) | All reports |
| --- | --- | --- |
| 00 | (266, 352) | 4572 |
| 00 | (1330, 1412) | 966 |
| 00 | both | none |
| 01 | (266, 353) | none |
| 10 | (1398, 1481) | none |

After suppressing the first high on 00, the second still occurs at
the original site and tick. Lowering it too removes the remaining
report. The **presence** of each report can be switched independently.
Its exact time depends on the other record and the first intervention.

## Verification and limits

[Result](../../../Rule30/WatchHeadCanalDyadResult.lean) imports the proofs
of the arbitrary-record reader, both regenerations and their literal
return, the diagnostic cuts and the all-time detector classification.
[Scan](../../../Rule30/WatchHeadCanalDyadScan.lean) proves that a packed run
matches ordinary Rule 30. The kernel checks all nine histories
through tick 8513. A protected steering front covers the window
from 8514 onward and the detector word is absent from all 137
rotations of the plate. Both edits remain outside the protected
region.

The stationary detector result covers the special **two-record**
installation only. The steering front gives this station a finite
reporting interval. The generic rotating queue relies on an external
reader, with no proved fixed alarm for arbitrary length. No source
input here halts, so none of these reports certifies a halt.

```sh
make orbit_fast
python -m research watch_head_canal_dyad
python -m unittest discover -s tests -p test_watch_head_canal_dyad.py
lake build Rule30.WatchHeadCanalDyadResult
```
