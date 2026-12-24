# A packet writes a computed bit, then uses the result again

The [three addresses](PrimeSwitchStripCompareOrderBridgeBankForkTerminal.md)
are selected by two local gates. The original 16 rows also have a
direct interaction. The two western input bits travel to the second
gate and operate on its result. Two additional literal bits can
select a further operation.

Let S be the AND of physical inputs C,D. On a single moving ray
603583 the actual cell values are as follows.

| Tick | Cell value |
| ---: | --- |
| 8 | S |
| 60487 | NOT S |
| 60488 | A XOR S |
| 60489 | A when B is one, otherwise S |
| 60490 | (F XOR B) XOR (E OR previous value) |

At every intervening tick from 8 through 60487 the stored bit is
readable up to a known 16-tick phase. In particular, if A is one
and B is zero, the value is first complemented relative to S and
then restored. If B is one, the very same operation writes A
regardless of S.

## The controls are physical cells

The two cells immediately west of the target, in ray coordinates,
supply these Rule 30 inputs.

| Tick | Left input | Middle input |
| ---: | --- | --- |
| 60487 | NOT A | 0 |
| 60488 | A XOR B | B |
| 60489 | F XOR B | E XOR (A AND B) |

The AND term in the last middle input can only be high if the old
target is already high. The OR therefore has the same value as E
OR the old target. Independently of C and D, choose F = M XOR B.
Then E = 0 selects hold or invert according to M. With E = 1
the same choices set the target to one or zero.

The original rows have E = 0 and F = 1. On these rows, whenever
the first gate enables the second address choice, the restored
bit at tick 60489 still identifies the selected address. The
address theorem applies to those original inputs. The contact
itself works for all 64 cases. It only needs the initial interval
482603 through 603583 and allows completely arbitrary cells on
both sides.

These are three successive operations on one stored result.
The packet has a fixed lifetime. Repeating it without preparing
a new supply of instructions remains open.

## Verification

The first ray of the packet advances by two indices per tick.
Its controls are unaffected by the packet and come from the
verified periodic strip. Each of the next four histories obeys
a triangular XOR recurrence. A parallel scan proposes their
packed bit sequences. The kernel checks every transition,
including all 60488 steps, against the initial bits and the
16 phase classes of the reference strip.

* [Characteristic](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollision.lean#L51) and [stored value](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionReference.lean#L67)
* [Packed recurrence checks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionScan.lean#L33)
* [Mix, replace and restore](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionWrite.lean#L42)
* [Next physical command](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionCommand.lean#L45)
* [All six inputs and the original branch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionProgram.lean#L28)

The separate [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_collision.py) crops to the required interval,
runs all 64 inputs with blank exteriors and checks the first and
last storage periods and all three transitions. The unit tests
check the local truth tables.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_collision
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_collision
```
