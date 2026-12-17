# A regenerating Relay with a stationary Climb alarm

A [Relay](../../forward_loom_braid/relay/README.md) reads two bits, computes a gate,
moves its output into the next register and takes a fresh pin. This
construction connects the last read to a [Climb switch](../../coupler/climb/README.md)
on the same Rule 30 orbit. A single observer can watch site 0 from tick
zero, even during initialization.

Choose any nonnegative m. Program 16m+12 gates, each independently NOR,
OR, keep (d AND NOT b) or implication. Specify the incoming pin on each
of the 16m+11 resets and a desired final bit c. **Now choose** the old
register d, the first input b and arbitrary cells beyond the first
station. The rest of the initial row is the same for every choice.

* If the final gate returns c, the first vertical `000` at site 0 ends
  at tick 403n+311, where n = 29m+21. The first vertical `00` at −7
  ends thirteen ticks later.
* Otherwise both words remain absent forever.

The program size and readout opportunity are fixed at installation.
The gate chain stores one bit. This does not detect a first queue
exhaustion of unknown date.

## How the two computations meet

Write k = 16m+11 and T = 29k+17 = 16n. Let S = 123n+124 and J = S+16k−2.
The west background through site 0 is the period-533 Canal field in
phase zero. An arbitrary periodic east background can start at J+15.

| Tick | Physical site | Meaning |
|---|---|---|
| 0 | J, J+13 | Literal b, d |
| 29j | J−16j, J−16j+13 | Current pin and memory, for 0 ≤ j ≤ k |
| 29j+17 | J−16j+2 | Actual gate output |
| 29j+29 | J−16j−3 | Same output in the next register, for j < k |
| T | S | Last output, also the raw switch input after 3n fresh repairs |
| 403n+310 | 0, 1 | First `01` when the output matches c |

At time u draw the cut at R+u, with R = S−T = J−45k−15.
Only cells at or east of R affect the east side of this cut. The
western strip can be computed by inverse evolution with a reference
Relay whose two inputs and eastern continuation are all zero.
This works for **every** actual input because the two eastern sites
touching the cut agree with the reference at all ticks u < T.

For u = 29j+t and j < k the rightmost possible dependency at the start
of round j lies at most −45(k−j)−14+2t ≤ −3 relative to the station.
The western command deck there is independent of the data. For j = k
the regenerated pin is fixed. A kernel check covers both register
values, both pins, all four gates, every four-bit continuation and all
17 ticks. The final output at u = T is free to differ. This is exactly
the cell tested by the switch.

## Verification

* [Table](../../../Rule30/CanalClimbRelayTable.lean), [guard](../../../Rule30/CanalClimbRelayGuard.lean)
  and [seam](../../../Rule30/CanalClimbRelaySeam.lean) prove boundary independence.
* [Board](../../../Rule30/CanalClimbRelayBoard.lean) proves that the reference
  strip works with the chosen data. [Run](../../../Rule30/CanalClimbRelayRun.lean)
  proves the initial two-cell variation, arbitrary continuation and
  complete physical trace.
* [Alarm](../../../Rule30/CanalClimbRelayAlarm.lean) proves both all-time
  equivalences and first dates. On a separate copy at T, forcing
  site S to v causes the returning `01` exactly when v = c.
  The ordinary execution uses no intervention.

Run `python3 -m research canal_climb_relay` for NOR followed by eleven holds.
The four inputs share one strip. On 00 the last gate produces 1 at
(336, 2707) and the first `000` ends at tick 8774. The other three
inputs stay silent. Add `-m 1` for 27 resets and a first report at
20461. [Tests](../../../tests/python/canal/test_canal_climb_relay.py) replay the ordinary
rows, arbitrary tails and a one-cell diagnostic veto. Finite replays
check timing. The infinite silence result is in Lean.
