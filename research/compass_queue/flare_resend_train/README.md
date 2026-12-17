# Four missed packets and a catch

A moving cyclic tag Queue controls repeated copies of the same six-cell
pattern at one fixed Flare receiver. **Four copies miss. The fifth
breaks the clock.** The receiver needs no external phase advice. A
separate diagnostic edit at a generated head removes just the last
copy through the original catch.

## What counts as a packet

Watch sites 17 through 22 for the word `111101` in increasing site
order. On the next tick its central four cells, sites 18 through 21,
change from `1110` to `0000`. We call that next tick the completion
time. The four zeros follow from the six-cell word under Rule 30.

On a running [Port](../flare_port/README.md), simultaneous lows
at 3 and 6 qualify a contact. Before the first catch this happens only
at phase 9 of an eleven-tick rhythm. A packet completing then has both
required data cells low and is accepted. One completing at phase 7 is
ignored. Neither a late data test nor the reader has to choose a moment
to sample the physical output. It is the first `00` at site 2.

### Two different phases guarantee delivery at the receiver

The [open-gate proof](../../../Rule30/CompassQueueFlareResendTrain.lean) tracks
ten cells over a cycle with both possible eastern neighbors allowed on
each step. Once the gate has opened, a six-cell packet that misses
before the first catch can complete **only at phase 7**. Consequently
if two packets reach the receiver after opening and their separation
is not divisible by 11, the first catch occurs no later than the second
completion. [Train.receives](../../../Rule30/CompassQueueFlareResendTrainAccept.lean)
bounds the heartbeat break by that completion time plus 30 ticks.

The theorem has no finite time limit or assumption on the eastern tail.
For a receiver shifted 13n sites east, the bound increases by 26n ticks
while site 2 remains fixed. The [two-miss bound](../flare_resend_limit/README.md)
counts **qualified** low arrivals only. The four misses here are raw
packets at an unqualified phase. They do not use those two allowances.

## The source and its two generated heads

Use the [one-rule program](../../flare/repeat/README.md) which deletes its first
bit and writes one fresh high only if that bit was high. Place a
25-bit patch at site 9 with the least significant bit first. Use
Flare bit 38+i at i < 9 and zeros above the patch. On input zero
install `0x1cf6c78`. On input one install `0x1ef6c78`.
**Only site 30 changes.** No timing calculations enter the installation.

The [Binary reader](../../../Rule30/CompassQueueFlareResendTrainSource.lean)
locates the heads of the high run at ticks 9(2ᵏ−1) for all k ≥ 0.
It is external. The second and third generated heads at (27, 54)
and (63, 89) are both physically high. The same sites on the zero
run are both low. Changing the first of these two generated heads
on a diagnostic copy turns the second low, 36 ticks later.
[Train.headChain](../../../Rule30/CompassQueueFlareResendTrainVeto.lean)
proves that change and the unique intervening Queue move. Each edit
also eliminates every high-head parse at its own launch.

## Following one orbit

The entrance is open at tick 31 on the high input. Packet completions
at 84, 128, 216 and 238 all have residue 7. The fifth at 317 has
residue 9. The separation between 128 and 317 is 189, so the general
theorem already implies a clock break by 347. Direct timing proves
that is the exact first break.

| Run | Packet completions through 317 | First catch | First `00` ends | First `0011` |
| --- | --- | ---: | ---: | ---: |
| Zero input | None, forever | Never | Never | Never |
| High input | 84, 128, 216, 238, 317 | 317 | 347 | 348 |
| Flip generated head at (27, 54) | 84 | 636 | 666 | 667 |
| Flip generated head at (63, 89) | 84, 128, 216, 238 | 438 | 468 | 469 |

The first two rows are ordinary runs. The two edits are separate
one-cell interventions to test causal dependence. They delay the
alarm. The first packet at 84 survives both edits, so the table gives
no reason to assign that packet to either tested head. The
[trace checker](../../../Rule30/CompassQueueFlareResendTrainScan.lean) and
[packet histories](../../../Rule30/CompassQueueFlareResendTrainPackets.lean)
cover every tick through the fifth packet, including off-phase ticks.
The [negative proof](../../../Rule30/CompassQueueFlareResendTrainQuiet.lean)
excludes the entire signature forever on zero. The
[timing result](../../../Rule30/CompassQueueFlareResendTrainResult.lean)
checks the normal alarm and the first spatial report after each edit.

## What remains

This source repeats a marked high indefinitely. Its zero input empties
and stays silent. The result gives a physical connection to a retrying
source but no general mechanism for starting it on queue exhaustion.
The receiver theorem also requires the packets to reach its six sites
with different phases. It does not guarantee passage through an
arbitrary intervening computation.

```sh
make orbit_fast
python -m research compass_queue_flare_resend_train
python -m research compass_queue_flare_resend_train --station 13
python -m unittest discover -s tests -p 'test_compass_queue_flare_resend*.py'
lake build Rule30.CompassQueueFlareResendTrainResult
```

The [raw replay](compass_queue_flare_resend_train.py) checks the two
periodic tails and ordinary light cones through tick 667 + 26n. The
infinite statements come from the proof.
