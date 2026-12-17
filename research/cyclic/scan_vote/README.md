# A live majority relay every fifteen ticks

Give Rule 30 any three independent bits A, B and E. At a site j,
E may be the **last bit to arrive** from a different computation.
It has a low guard at j−1. Everything east of j is free.

Place this 33-bit word at sites j−32 through j, low bit first.

```text
0x6013062c | (A << 19) | (B << 22) | (E << 32)
```

A is at j−13 and B at j−10. After 15 ordinary ticks the cells at
j−17, j−16, j−15 contain `1, 0, majority(A,B,E)`. In particular
the output fits the next relay's last three input sites exactly.

| A B | New bit |
|---|---|
| 00 | Zero |
| 01 or 10 | Incoming E |
| 11 | One |

## Why a whole chain can be prepared

Through those 15 steps the moving pair starting at j−32 follows
the same trace on **all eight inputs**. Its values, encoded as
the western bit plus twice its eastern neighbor, are
`032130302111212`. This permits the western row to be prepared by
the [inverse with fixed drive](../../../Rule30/HiddenTileRestartInverse.lean).
An arbitrary prescribed western continuation can be recovered at the
output, subject only to the high immediately west of the low guard.

[Gate](../../../Rule30/CyclicScanVoteGate.lean) proves this common trace,
the three independent pin positions and the exact return interface.
[Chain](../../../Rule30/CyclicScanVoteChain.lean) proves that any finite list
of pairs can be installed in advance. Stage i starts at j−15i on tick
15i. It reads its own two literal sites along with the actual preceding
result. The lower preparation depends on the fresh pairs and final
target, never the incoming bit. One more tick with a different western
preparation gives a [Boolean complement](../../../Rule30/CyclicScanVoteInvert.lean).

These are finite chains of gates traveling west at one site per tick.
With fixed pairs the output is either constant or the incoming bit.
A general controller would still need a mechanism supplying its own
fresh inputs as it runs.

## Replay

```sh
lake build Rule30.CyclicScanVoteInvert
python3 -m research cyclic_scan_vote 011000011110 --source 1
python3 -m research cyclic_scan_vote 010101010101 --source 1 --flip 2
python3 -B -m unittest discover -s tests -p test_cyclic_scan_vote.py
```

The second example changes a single live bit at tick 30. The complete
lower plate, later fresh inputs and target stay unchanged. The edit
is a separate diagnostic, and the normal runs have no interventions.
