# The comparison itself signals a repeated maximum

The [serial scan](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerial.md) follows a record point moving
east. One site west of it is the ray on which the earlier read
computed its comparison. At a new contact **Rule 30 either keeps
or flips the bit on that same comparison ray**. The operation is
complete within three ticks of contact.

| Contact | Comparison ray | Action on a second target Z |
|---|---|---|
| Return to the current maximum | Keep | Toggle when U is high and X = Y |
| Reach a deeper address | Flip | Toggle when X = Y |

Here U is the value on the earlier comparison ray at contact.
It can have changed since that comparison. X, Y and Z are the
three cells immediately farther west. The write on Z takes two
ticks in both cases.

## How to read the result

As in the serial scan, discard candidate pairs that fall before
reaching the record point. If the western member meets the point,
also discard the pair when its eastern member is low. All remaining
contacts are either equal or deeper.

At contact, record the value U. Look one cell east of the record
point for the first low, starting immediately. **One tick after
that low**, check the value on the moving U ray. Equality to the
recorded bit signals an alarm. The guard goes low within two ticks.
Thus the physical update gives the same answer as comparing read
depths. The earlier serial proof shows an alarm occurs if and only
if this controller's read depths are bounded.

The local reason is simple. With the guard high, the two cells U
and B at the comparison and record sites both flip, preserving their
XOR. With the guard low, the next U is their XOR. B at contact is
low exactly on a return to the same depth. Meanwhile the farther
target receives the following write using the values at contact.

`Z ← Z XOR ((U OR B) AND [X = Y])`

## Repetition and independent operands

On the original blank seed, every doubling of the launch number
from 1 reaches a new record. The old comparison ray flips on each
of these contacts, at arbitrarily deep addresses.

A [missing depth](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlot.md) can give the other control
at the same launch number. For either branch, four literal sites
in the initial row suffice to provide all 16 combinations of U, X,
Y and Z at contact. On the branch with a finite maximum, the
prepared four-bit action recurs every eight visits to that maximum
or sooner, with no further input.

The two branches can use different addresses and different relative
contact ticks. The sixteen preparations are separate orbits. The
observer still follows the earlier comparison path and the incoming
pair. A fixed stationary detector and arbitrary program execution
remain open.

## Checks

- [Port](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPort.lean), [Meet](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortMeet.lean)
  and [Release](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRelease.lean) give the timing and XOR.
- [Contact](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortContact.lean) and [Route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRoute.lean)
  identify the earlier comparison path and prove exact agreement
  with the serial alarm.
- [Action](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortAction.lean) proves the two-tick write.
  [Load](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortLoad.lean) and [Rank](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRank.lean)
  handle arbitrary operands and the continuing blank orbit.
- [Replay](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortReplay.lean) and [Table](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortTable.lean)
  prove the return bound and both sets of preparations.
- [Native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port.py) checks both 16-entry tables, eight
  visits of separation on the held branch, and three one-cell
  changes to the blank run. The script specifies contacts to audit.
  The serial replay separately tests the clock at every tick.
  Run `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port`.
