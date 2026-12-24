# Literal writes to arbitrarily high registers

[Phase loading](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords.md) places any finite binary word at a
fixed sequence of increasing register positions. The following
experiment fixes one such prepared row, then varies **only three
initial cells**. Two encode the command A, B. The third is the
old bit V of a selected register. Every intervening cell stays
identical across all eight preparations. Once started, each row
evolves under ordinary Rule 30.

## The command and the readback

At tick 3 the controller at ray 58287 computes Q = A AND B.
It enters the [repeating selector](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive.md)
with the same indefinitely recurring address decisions as before.
The register operation below and this selection share the two
initial inputs. The leading signals start at those inputs, so
the measured value Q does not have to catch up to them.

Let J be any selected register and G the higher command pin. For
odd J take G = 58286. For even J take G = 58285 and complement
both literal inputs. Place B at G−1, with the same orientation as A
at G. Let T = (J−1−G)/2. Every register J in the proof is beyond
229338, so T is at least 85526. Through tick T the target reads V
up to the reference phase, independently of the command.

At tick T the guard J−1 contains A. Ray J−2 holds B XOR a fixed
bit that can depend on A and the prepared row. Write X for the
actual old value at J at tick T, and N for the new one at T+1.

| A | N | J+2 at T+2 |
|---|---|---|
| 0 | X XOR B XOR a fixed bit | NOT N |
| 1 | Q XOR a fixed bit | N XOR (NOT X) |

Thus the two commands implement all four unary functions of V,
including a write independent of V. On that write the next two
ticks also recover a combination of the old and new values.
The first cell above the register is already high on the
prepared row. Its value follows from the register's earlier
flips and quiet guard.

## One command reaches many registers

Keep all the initially loaded data. The same pair of pins controls
every loaded register of the matching parity at successively later
contacts. In the reversible case a change to **one** command pin
complements each such register relative to the undisturbed row.
No separate adjustment for the individual receivers is needed.

At least one orientation reaches arbitrarily many ranks by the
pigeonhole principle. The proof does not identify which parity is
infinite. For any finite width both lists of positions are
computable. All preparations share a fixed periodic left exterior
and a blank right exterior. Their finite patch sizes may be immense.

Each statement about an update holds at its own contact. The
argument leaves open how to retain the changes, revisit them, or
send their readbacks back to the controller. The writes proceed
on two leading edges of influence with a fixed schedule.

## Proofs

* [verified](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPin.lean#L28) and
  [computed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinGate.lean#L37) check the two pin
  orientations and the repeating controller.
* [installed and silent](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinBoard.lean#L49) give the
  simultaneous reference load. [literals and only](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinAddress.lean#L53)
  isolate the three inputs.
* [overwrite and arbitrary](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinWrite.lean#L43) and
  [program](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinAddress.lean#L74) give the unary commands.
* [preserved and distribute](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinBroadcast.lean#L37)
  and [schedule and west](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinSchedule.lean#L25)
  prove the common command and exteriors.
* [high](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinLatch.lean#L55) and
  [readback and mixed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinEcho.lean#L58)
  explain the extra output after the write.

## Finite replay

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin.py) checks all eight preparations
per row, every pre-contact tick of the guard and data, the
controller at ticks 3 and 32 and the two-tick readback.
The odd example uses the low branch of the steady 0x2473 orbit.
The even example uses a separate prefix followed by 10011 and a
blank interval. Its guard stays low through the required window.
Both examples use an initial high at J+1.

| J | T | N when A = 0 | N when A = 1 |
|---:|---:|---|---|
| 87867 | 14790 | NOT (V XOR B) | NOT B |
| 229338 | 85526 | NOT (V XOR B) | B |

These are finite tests at smaller addresses. Neither address is
one of the higher ranks guaranteed by the alternating controller
proof. The unit tests also use short examples at 58359 and 58358.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin
```
