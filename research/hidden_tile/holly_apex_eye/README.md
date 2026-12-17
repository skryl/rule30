# A receiver that keeps announcing a live eastern input

One Rule 30 receiver polls sites **116, 117 and 118** every
12,337 ticks. Call the sample a, b, c. The first time
`a && (b || c)` is true, the receiver latches. It keeps sending an
alarm forever. A stationary observer at **site −884** needs nine
samples and no clock input to recognize each announcement.

The entire east starting at site 29 is unrestricted. Four finite
eastern patches below trigger the first through fourth polls. The
western program and every other initial site are identical. The
proof does not guarantee independently chosen samples at successive
polls. In particular an eastern machine that stays quiet until its
own halt and then reaches a poll is still needed.

## What happens during one turn

| Offset | Waiting | Latched |
| ---: | --- | --- |
| 0 | Phase 5 at the register | Phase 13 at the same origin |
| 2,115 | High at −884 | Low at −884 |
| 12,112 | Sites 114,115 read 01. The next three sites supply data. | The same two sites read 11. The next three read 101. |
| 12,337 | Phase 13 on success or 5 otherwise | Phase 13 for all eight data triples |

The [receiver](../../../Rule30/HiddenTileHollyApexEye.lean) uses an
[Apex launch](../../tag_relay_apex/overview/README.md) with distance 995. The earlier
phase-five arrival leaves only the 01 header fixed at the port.
Phase thirteen instead supplies stock. A 339-cell landing uses
key 14173 for one tick and fourteen spins. [Sixteen certificates](../../../Rule30/HiddenTileHollyApexEyeCode.lean)
cover both headers and every data triple, with nothing prescribed
beyond them. [The return](../../../Rule30/HiddenTileHollyApexEyeRun.lean)
restores the entire western control on every visit. The same proof
gives its ultimately periodic extension.

## Read a single site at any time

At candidate tick t, require highs at offsets 19, 424, 515, 617,
1006, 1309, 1612 and 1915. Require a low at offset 2115.
[The detector](../../../Rule30/HiddenTileHollyApexEyeAlarm.lean) matches
exactly at t = 12337k when some poll strictly before visit k
succeeded. Confirmation takes another 2,115 ticks. The statement
includes every start in the gaps and every crossing of a boundary.

The first four highs locate the launch inside its known prefix.
Closer to the next turn at least one required high would fall
inside that turn's guaranteed blank ticks 22 through 423.
This leaves the last bit to identify the latched branch. A later
copy is available beyond any finite observation blackout.

## Replay

The patch strings start at site 29 in increasing site order.
The rest of the east is zero. The full tests check every complete
detector window through the stated horizon.

| Patch | Samples through first success | First detector start |
| --- | --- | ---: |
| 1000 | 101 | 12,337 |
| 0000 | 010, 101 | 24,674 |
| 0111 | 010, 100, 111 | 37,011 |
| 1001 | 010, 010, 010, 101 | 49,348 |

```sh
lake build Rule30.HiddenTileHollyApexEyeWrite
make orbit_fast preload_fast
python -m research hidden_tile_holly_apex_eye --east 1001
python -m research hidden_tile_holly_apex_eye --east 0100 --flip 0 116
APEX_EYE_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_eye.py'
```

The second command-line example deliberately clears a high at the
first arrival. That turns 101 into 001. On this particular row the
next sample is 101, which sets the latch one turn later.
[The intervention theorem](../../../Rule30/HiddenTileHollyApexEyeWrite.lean)
allows every assignment of the three sites at a poll. Once set, the
latch survives arbitrary replacements of those three bits at every
subsequent poll. These replacements are causal tests, separate
from the ordinary unedited dynamics.
