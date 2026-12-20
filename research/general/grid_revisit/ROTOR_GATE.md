# A live zero flag controls an underflow marker

A Rule 30 register subtracts one on every 272-tick turn. When its
three low bits reach zero, the orbit generates a one-bit command E.
That bit controls the stored high bit H. At four-bit zero a 12-cell
word appears three ticks after E. A different initial mode keeps
the same marker absent forever.

The detector is **moving**. At tick t its leftmost site is
`−57950 + t`. Read 12 adjacent cells toward the right on every tick.
The marker is `100010111000`. It needs no turn counter and no
comparison with a deadline. Its occurrence reports the underflow.
Rule 30 and the subtraction continue, so underflows repeat.
There is no claim that a fixed site sees the same event.

## A one-cell difference

The initial stock is blank on the west and periodic on the east.
At value 4 the two possible 22-site records differ only at site
−57,937. The same is true at value 12. The following traces come
from ordinary orbits with no edits.

| Initial mode | Three low bits as an integer | H | Marker ticks for initial value 4 |
| --- | --- | --- | --- |
| Run | 4, 3, 2, 1, 0, 7, 6, 5, … | Toggle on low zero | 1,239, 5,591, then every 4,352 ticks |
| Hold | 4, 6, 4, 6, … | Unchanged | None, for all time |

The run mode accepts all 16 initial values. Its exact marker rule is
`t mod 4352 = 272*initialValue + 151`. For initial value 4, E is high
at tick 1,236 and H changes from zero to one by tick 1,360.

## How the flag drives the marker

Write J = −57,928. A ray j at tick t means ordinary site j+t.
At the start of a turn the same three [rotor](ROTOR.md) bits encode
the low value `v = 4*Z + 2*Q + (1−G)`. The new register H is a
separate site. With westernmost bit least significant the record is

```text
ray       J−22  J−21 ... J−19  J−18 ............... J−1
data        H   auxiliary(v)   0x29f00 + Z + 2*Q + 16*G

word = H + spare[v] + 16*(0x29f00 + Z + 2*Q + 16*G)
spare = [10, 0, 0, 6, 6, 6, 2, 8]
```

The auxiliary encoding uses only the initial low value. Each
subsequent turn reconstructs the entire encoding by Rule 30.

| Offset within a run turn | Ray | Observed value |
| --- | --- | --- |
| 0 | J−22 | H |
| 15 | J−20 | Low value is nonzero |
| 148 | J−21 | E = [v=0] |
| 151 | J−22 through J−11 | Marker iff E and H=0 |
| 272 | J−22 | H XOR E |

Two one-site diagnostics distinguish causal dependence from observing
the same signal twice.

* Suppress E at any four-bit underflow. H then holds. The marker
  disappears on that turn and **never occurs again**. The low three
  bits keep subtracting on their original schedule. The intervention
  sends the 22-site record into a different recurring orbit.
* Raise the enable bit on a sleeping orbit at any turn boundary.
  If the low bits are 4, subtraction starts and the marker follows
  the run rule from that moment. If they are 6, the same enable
  starts a silent cycle. The diagnostic pulse is supplied externally.
  The initial run and hold programs need no such intervention.

## Verify

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate 4 --turns 22
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate 4 --turns 22 --suppress 4
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate 4 --asleep
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase_fork_wake_subtract_epoch_rotor*.py'
```

The replay uses the accelerated runner and checks every tick over
the requested interval. The Lean proof covers all ticks.

* [Gate](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGate.lean)
  and [GateEdit](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateEdit.lean)
  prove arithmetic, the equality bit and H's response.
* [GateCheck](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateCheck.lean)
  checks all 272 offsets on each of 16 run, 16 silent and four hold
  records by kernel reduction.
* [GateMark](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateMark.lean)
  lifts these checks to an all-time moving detector.
* [GateStop](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStop.lean)
  proves that suppressing E cancels all future alarms.
* [GateProgram](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateProgram.lean)
  gives the common exteriors, input pin and phase-sensitive reactivation.

[The stationary continuation](ROTOR_STATION.md) now detects a generated
underflow at a fixed site on a lap chosen by the initial alignment.
An unbounded computation deciding the reporting lap autonomously
and an internal replacement for the later enable interventions remain open.
