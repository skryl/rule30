# One column detects a Canal contact

A detector watches one fixed site on every tick. It keeps the last five
bits and signals when the five-bit word occurs nowhere in the repeating
clock `0110101111001`. Allow words crossing the wrap. No phase, armed
tick, queue address or moving observation point is needed.

Suppose the Canal medium initially fills all sites through station
`b` in any phase. The east side is arbitrary. The detector at `b`
reports **if and only if** the pair `01` ever occurs at `b,b+1`.
Even a contact on the initial row is covered.

| Phase at first contact | Five readings at b starting then |
| --- | --- |
| 0 | `00110` |
| 3 | `00001` |
| 5 | `00100` |
| 10 | `01010` |
| 11 | `00001` |

Rule 30 forces all five readings from sites `b−4` through `b+1`.
None of the four words occurs on an intact clock. If the first contact
is at tick `T ≥ 3`, the detector first signals at `T+1`. Earlier contacts
force a signal at `T+4` at the latest.

Phase 11 also admits two simple vertical tests. At `b`, the first
`000` ends at `max(2,T+1)`. At `b−7`, the first `00` ends at `T+14`.
With no contact both tests stay silent forever.

## A delayed contact with a single-bit veto

At phase 11 put the following finite words east of the station, with
the low bit at `b+1` and zeros beyond. Both runs evolve autonomously.

| Initial east word | First contact | Five-bit alarm | First 000 at b | First 00 at b−7 |
| --- | --- | --- | --- | --- |
| `0x27316` | 39 | 40 | 40 | 53 |
| `0x27336` | Never | Never | Never | Never |

The preparations differ at `b+6`. As a separate diagnostic, clearing
only `b+1` at tick 39 of the active run also prevents every subsequent
contact. This modified row enters the certified quiet set two ticks
later. The diagnostic edit plays no part in either autonomous run.

The [single-site criterion](../../../Rule30/QueueVetoFive.lean),
[one-tick response](../../../Rule30/QueueVetoEarly.lean),
[vertical tests](../../../Rule30/QueueVetoAlarm.lean) and
[delayed example](../../../Rule30/QueueVetoSample.lean) are proved in Lean.
The outstanding step is to have an arbitrary cyclic tag computation
cause such a contact exactly on its first marked read.

```sh
lake build Rule30.QueueVetoSample
python3 -m research queue_veto_contact
python3 -m unittest discover -s tests -p 'test_queue_veto_contact.py'
```
