# Every western phase at a direct Track warning

At a genuine [ten-cell warning](../../track/voltage/README.md), wait 2ʲ strobes
after command j. The raw voltage is at moving tap j+1. **An intact
Flare half reaching all the way to that tap forces an explicit finite
bound on j, regardless of its phase.** This holds without specifying a
receiver, the guard to the east, or a preferred western phase.

Let P be the stride in ordinary ticks, E the initial age and D the
header coordinate minus the start of the finite encoded patch. The
[bound](../../../Rule30/QueueVetoFuseTrackSpliceBlocked.lean) is

    j ≤ max(D + 181 + floor((23 P E + 79)/3), 4D + 736).

The theorem includes δ extra ordinary ticks along the moving ray for
any 2δ ≤ j. It also covers the echo after `2^j + k·2^(j+2)` strobes
when either k or P is divisible by 13. Under the compiled Track
hypotheses, [requiring any such contact on each halting input](../../../Rule30/QueueVetoFuseTrackSpliceResult.lean)
would let a bounded simulation decide halting.

This addresses a western half extending up to the raw tap. It leaves
open an intervening region of other cells, asynchronous echoes and
different media. The [local transmission result](../fuse_history/README.md)
still applies whenever its physical hypotheses hold.

## Why the phase choice is insufficient

The total age of the direct voltage is 2054 · 2ʲ. In units of the
period of tap j+1 this is an odd return. All higher rays agree with
the initial row after E further strobes, and the tapped ray differs.
[Correcting that one bit in the proof](../../../Rule30/QueueVetoFuseTrackSpliceTransfer.lean)
allows the [inverse speed bound](../fuse_reverse/README.md) to recover
the eastern medium. No intervention is made in the actual evolution.

At a sufficiently deep tap this forces a junction of a western Flare
half and 184 eastern Flare cells, the first of those cells flipped.
The phases differ by 40 times the total clock age in ordinary ticks,
modulo 143. As 2054 is divisible by 13 the phases have the same residue
modulo 13. All 143 × 11 such pairs are covered.

Suppose the initial medium is intact strictly west of A. At physical
tick T, a junction at site s requires

    26T ≤ 3(s − A) + 359.

On the moving tap r, where s = r + T, this becomes
`23T ≤ 3(r − A) + 359`. It cannot hold for a sufficiently deep r.
The command rank bound includes the margin needed to force the
184-cell junction in the first place.

## Verification

The [inverse step](../../../Rule30/QueueVetoFuseTrackSplice.lean) uses a literal
010 in the known output to fix a high input bit. Checking one ordinary
forward step then certifies the entire input to its west.
[Each transition](../../../Rule30/QueueVetoFuseTrackSpliceTransition.lean)
also certifies a bound on the movement of the first disagreement.
The [packed table](../../../Rule30/QueueVetoFuseTrackSpliceBook.lean) has 4,743
transitions plus padding and the [entry table](../../../Rule30/QueueVetoFuseTrackSpliceEntry.lean)
has 1,573 phase pairs. Lean checks both in the kernel and
[iterates](../../../Rule30/QueueVetoFuseTrackSpliceBound.lean) the result for
arbitrary T. The [generator](queue_veto_fuse_splice.py) reconstructs
both tables. The [independent tests](../../../tests/python/queue_veto/test_queue_veto_fuse_splice.py)
also check every transition using all four possible eastern input pairs.
