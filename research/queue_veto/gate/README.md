# Which eight-tick warnings can be vetoed?

At a [Canal](../../watch_head_canal/overview/README.md) receiver with a first `01` on tick
T ≥ 16, the fifth eastern cell is always high eight ticks earlier.
Clearing it at that instant can leave the contact unchanged, suppress
that contact or shut off the receiver forever. Two nearby cells tell
these cases apart.

| Sites 1 through 5 at T−8 | Possible nine-cell words | Effect of clearing site 5 |
|---|---:|---|
| `01011` | 1 | Silence forever at this and all western stations |
| `01101` | 3 | No contact through T. A later contact is possible. |
| `01111` | 10 | First contact still at T |

Sites are counted eastward from the receiver. The theorem assumes
only the standard medium up through the receiver at initialization.
The starting phase and the entire eastern half are free. The comparison
copy with one bit cleared is a diagnostic intervention. The original
first contact comes from ordinary Rule 30.

## A nine-cell switch

The first row forces `010111100` at sites 1 through 9. This gives
a separate pair of ordinary initial conditions. Start the medium in
phase 3 and use one of these words, leaving every cell beyond it free.

| Initial strip | First `01` at sites 0 and 1 |
|---|---|
| `010111100` (`0x7a`, low site first) | Tick 8 |
| `010101100` (`0x6a`) | Never. A closed quiet state forms by tick 2. |

The ninth cell matters. With only the first eight cells fixed, the
zero-tailed initial values `0x17a` and `0x716a` are counterexamples.
The first misses tick 8 and the second gives first contact at tick 34.

## Proof and limitations

The [backward check](../../../Rule30/QueueVetoGateSet.lean) excludes all but
fourteen nine-cell words. [Explicit trajectories](../../../Rule30/QueueVetoGateExamples.lean)
realize each of them with first contact on tick 16. The
[control theorem](../../../Rule30/QueueVetoGateControl.lean) classifies the
edited copies. The [switch proof](../../../Rule30/QueueVetoGate.lean) checks
both values of the control and both shorter counterexamples.

The [earlier warning result](../../canal/ancestry_eight/README.md) needs a longer
quiet history to exclude false warnings. Here the premise is a genuine
first contact. A cyclic tag sender would still need to produce the
correct control from its running data and avoid premature contacts.

```sh
lake build Rule30.QueueVetoGateExamples
python3 -m unittest discover -s tests -p test_queue_veto_gate.py
```
