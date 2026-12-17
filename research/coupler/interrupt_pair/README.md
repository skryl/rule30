# Two neighboring bits control a later result

Two literal initial bits at sites 105 and 106 can send a packet,
cancel all future reports, or leave the computation and its receiver
unchanged. This works whenever a [Climb](../../canal/climb/README.md) originally
has two complete cycles ahead.

| Initial command | First `01` at sites 0,1 | First vertical `000` ends at 0 |
|---|---:|---:|
| 00 | 336 | 337 |
| 01 | Original result | Original result |
| 10 | Never | Never |
| 11 | 323 | 324 |

The equal commands send a standard packet. Each further station 41
cells west receives it 129 ticks later. The second vertical alarm,
`00` at −7, follows the first vertical alarm by 13 ticks.
On a forever-quiet reference the two adjacent cells therefore
compute equality, detected without a time limit.

## Why opposite orders differ

The [unmodified pair](../interrupt/README.md) is always 01. A single
change launches either the early or late packet. Changing both
produces one [common 216-cell word](../../../Rule30/CouplerInterruptCancel.lean)
at tick 16. It differs from the normal repair only inside the new
third link. The rest of the row to the east of the disturbance follows
the original execution. A [verified projection](../../../Rule30/CouplerInterruptPairTable.lean)
allows both possible eastern bits on every subsequent step. It locks
station 41 at tick 385 and keeps site 0 silent forever.

The [four commands](../../../Rule30/CouplerInterruptPair.lean) apply to any such
reference, including one that eventually sends. The
[alarm proof](../../../Rule30/CouplerInterruptArmed.lean) covers both stationary
vertical tests from tick zero.

## Four independent inputs on a regenerating Relay

The [gated Relay](../../../Rule30/CouplerInterruptRelay.lean) adds these two
command cells to the [Relay program](../../canal/climb_relay/README.md), alongside
its old register and input pin. All other initial cells stay fixed.
Every physical gate still produces its programmed result on every
command, including the cancellation. The natural 01 setting lets
the generated final result determine whether a report arrives.

For one NOR followed by eleven holds with fresh zero pins, the
generated result reaches site 2707 at tick 336. With command 01,
the first vertical `000` ends at tick 8774 exactly when both
Relay inputs were zero. Command 10 suppresses the report even then.
[Tests](../../../tests/python/coupler/test_coupler_interrupt_pair.py) replay all sixteen
assignments and check each programmed output.

The commands are written at initialization. The number of programmed
gates and opportunities to report remains finite. An autonomous
command sourced from an unbounded queue computation is still missing.
