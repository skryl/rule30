# One input bit sends a packet across 3n freshly built links

For any n, install one finite strip on the period-533 Canal medium.
Change just one cell in the blank space to its east. Both rows build
three new links every sixteen ticks. The high input then sends a packet
back over all the new links. The low input leaves the receiver quiet
forever.

Read site zero every tick from the beginning. Stop on three consecutive
zeros. The [detector proof](../../../Rule30/CanalClimbClock.lean) covers all ticks,
including preparation. It has no timing input.

| Cycles n | Repaired links | Input site | Launch site | First 000 ends on high | Low |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 135 | 0 | 350 | Never |
| 1 | 3 | 274 | 123 | 753 | Never |
| 3 | 9 | 552 | 369 | 1,559 | Never |
| 40 | 120 | 5,695 | 4,920 | 16,470 | Never |
| n | 3n | 139n + 135 | 123n | 403n + 350 | Never |

## The two runs

Use the [Climb installation](../climb/README.md) with phase zero through
site 0, its 107n + 93 prepared cells and zeros beyond them. The input
lies at 139n + 135. Use zero for silence, one to send. In the latter
case **all** sites farther east may have arbitrary values.

During the 16n ticks of construction the high travels one cell west
per tick. It cannot influence the repaired region before completion.
The [trajectory proof](../../../Rule30/CanalClimbPin.lean) puts the input
exactly at b + 135, where b = 123n. Both rows have the following
structure at tick 16n.

```text
   clock through b     93-bit header      41 zeros     one input
  ────────────────┬────────────────────┬───────────┬─────────────
                 b                  b+93         b+134  b+135
```

The header is `0x1e1352db3117866bfd8a529c`, low bit first.
The [launch and lock proof](../../../Rule30/CanalClimbSeal.lean) separates
the outcomes.

* **High.** The standard `0x0adb` packet appears at b after 349
  more ticks, then 41 cells farther west every 129 ticks. First
  `01` at sites 0 and 1 is at 16n + 349 + 129·3n. The third
  consecutive zero at site 0 follows one tick later. The
  [certificate](../../../Rule30/CanalClimbTransfer.lean) checks all 4,028
  possible prefix entries and both incoming bits on every transition.
* **Low with blank continuation.** After 307 more ticks the station
  at b + 41 is in a closed set. All stations from b westward
  stay silent. The proof allows forever for a report to appear.

The input and the number of repairs are chosen at installation.
The circuit therefore transports a literal input across an arbitrarily
long repaired region. To use it for a general Queue, a live computation
still needs to supply a qualifying signal at an unreserved time.

```sh
lake build Rule30.CanalClimbClock
make orbit_fast
python3 -m research canal_climb_return 40
python3 -m research canal_climb_return --lean | diff - Rule30/CanalClimbTransfer.lean
python3 -m unittest discover -s tests -p test_canal_climb_return.py
```
