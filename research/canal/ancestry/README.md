# When can a Canal sender fire?

A first signal after **16 quiet ticks** has only one possible arrival
phase. A stationary detector can recognize it on every tick without a
timer. This applies to an arbitrary initial eastern half of the row.

Set the ordinary [Canal](../../watch_head_canal/overview/README.md) field through station
`b` at any initial phase `p`. A contact means `01` at sites `b,b+1`.
If there is no contact before tick 16, the following is exact.

| Observation | First contact at T | No contact ever |
|---|---|---|
| Phase and spatial bits at `b..b+3` on contact | phase 11, `0110` | — |
| Three consecutive lows at `b` | first end at T + 1 | never |
| Two consecutive lows at `b−7` | first end at T + 14 | never |

The detectors need no knowledge of T. The spatial `0110` here is
distinct from the logical [Siren](../../compass/siren/README.md) flag.

## Why the phase is forced

Keep only the five bits to the east. Allow the sixth bit to take
either value afresh on every tick. For each phase and each of the
32 five-bit words, bound the number of preceding quiet ticks, capping
the number at 16. For a quiet step from a state of bound r the new
bound must be at least min(16, r+1). Lean checks all 832 local cases.
Induction applies the bound to any ordinary trajectory.

At bound 16 the only contact states are at phase 11 with eastern
words 3, 11, 19 or 27, low site first. Each begins with `110`.
The cutoff is sharp. At phase 11, start with `0x4592` on the next
16 sites and zeros beyond. The first contact occurs at tick 15,
at phase zero. With fewer than 16 quiet ticks a five-sample
[all-phase detector](../../../Rule30/QueueVetoFive.lean) still recognizes
the existence of a contact.

## Can the sender itself wait?

To fit a particular header after k quiet ticks we can solve the
inverse problem exactly. Guess the two rightmost input bits. For
each known output bit y, the preceding left bit must be
`y XOR (center OR right)`. Reconstruct east to west, check the
station clock and reject earlier contacts. Each surviving branch
fixes one additional eastern bit. A successful path for an m-bit
header gives an initial prefix of m+k bits working with **every**
suffix. If the search fails, no initial eastern half can work.

| Target header at this station | Quiet past allowed | Shortest incompatible prefix |
|---|---|---|
| [Coupler](../../coupler/overview/README.md) at phase 4 | At most two ticks | 17 bits, `0xd0c7` |
| [Funnel](../../forward_loom/funnel/README.md) at phase 6 | Initialization only | 7 bits, `0x3c` |
| [Meter](../../watch_head_canal/meter/README.md) restored shield at phase 12 | Initialization only | 10 bits, `0x133` |

These restrictions assume the same local wall has remained intact.
They leave open a moving front and any receiver farther west.
Meter's restored shield is a diagnostic edit. The shortest prefix
lengths are independently checked by the finite tests.

For Coupler, start at phase 2 with 33 eastern bits `0x117f904be`
or `0x137f904be`. Changing only site `b+30` selects the low or high
contact at `b+31` two ticks later. This realizes the exact waiting
limit. A general cyclic tag halt would still need an autonomously
generated contact with **unbounded** waiting time and no false hits.

## Checks

[Backward step](../../../Rule30/CanalAncestry.lean) ·
[Admission](../../../Rule30/CanalAncestryTest.lean) ·
[Finite witness](../../../Rule30/CanalAncestryExact.lean) ·
[Sender bounds](../../../Rule30/CanalAncestryPorts.lean) ·
[Synchronization](../../../Rule30/CanalAncestryDepth.lean) ·
[Alarm times](../../../Rule30/CanalAncestryAlarm.lean)

```sh
lake build Rule30.CanalAncestryAlarm Rule30.CanalAncestryPorts
make orbit_fast
python3 -m research canal_ancestry
python3 -m research canal_ancestry --certificate
python3 -m unittest discover -s tests -p test_canal_ancestry.py
```
