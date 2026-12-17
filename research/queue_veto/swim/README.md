# A write-side bit controls a recomputed later decision

At any raw payload bit on the surviving [Surf](../surf/README.md)
job, toggle just the write-side cell immediately after it has been
sampled. From then on let the compact reader use the edited orbit
for every head, write mask and appointment. The chosen bit returns
inverted at **its own new appointment**. Every earlier head keeps
its ordinary value, even when intervening dates have changed.

The toggle is an external causal test on a separate copy. Ordinary
Rule 30 evolution is autonomous. Both copies use an external moving
parser for source interpretation.

## Two full physical replays

In both examples the intervention follows the sample at tick 28,673.
All 24 head and mask readings through rank 8 are replayed independently
by the native runner on each trajectory. The first six command times
remain unchanged. The next three differ.

| Payload | Copy | Rank 6 tick | Rank 7 tick | Rank 8 tick | Rank 8 appendant |
|---|---|---:|---:|---:|---|
| 0 | Ordinary | 204,801 | 974,849 | 1,105,921 | empty |
| 0 | Toggled | 200,705 | 954,369 | 1,085,441 | 11 |
| 1 | Ordinary | 200,705 | 970,753 | 1,101,825 | 11 |
| 1 | Toggled | 208,897 | 929,793 | 1,060,865 | empty |

## What persists

[Lean](../../../Rule30/QueueVetoSwimResult.lean) covers every finite payload.
The reader remains eligible through the selected command. Its
head samples and intervening mask samples remain strictly ordered.
The altered read is at least `2^(8+4|w|)` ticks after the write.
For raw bit `11n` the chosen command is always `8+44n`, so the
[change of appendant](../../../Rule30/QueueVetoSwimBranch.lean) above can
occur after arbitrarily many real commands.

Rule 30 propagates the changed site on the chosen moving ray.
The more easterly rays retain their original values. New write masks
on the west may change, and with them the compact reader's next
date. [The invariant](../../../Rule30/QueueVetoSwimRoute.lean) lets each
new block choose arbitrary mask bits while preserving all occupied
positions of the original payload. The affected head is therefore
still reached with exactly the opposite value.

The intervention theorem ends at the changed head and the resulting
choice of appendant. It does not guarantee that the remaining edited
suffix keeps its intended meaning. In the ordinary family the payload
still cannot decide whether the stationary alarm fires.

```sh
make orbit_fast
python3 -m research queue_veto_swim
python3 -m unittest discover -s tests -p test_queue_veto_swim.py
lake build Rule30.QueueVetoSwimBranch
```
