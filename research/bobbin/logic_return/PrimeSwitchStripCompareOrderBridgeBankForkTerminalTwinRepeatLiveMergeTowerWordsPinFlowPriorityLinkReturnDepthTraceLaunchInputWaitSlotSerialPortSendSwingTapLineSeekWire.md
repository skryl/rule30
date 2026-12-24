# An earlier XOR controls a distant literal write

An earlier [depth-six XOR](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep.md) on the selector orbit can
supply one input to a distant Toffoli gate. The second control
and target are both independent literal cells. The next tick
combines the result with a second XOR on the same four-bit record.

## Layout

The B cell is high. Count depth westward from B. Put E at depth
8, then start a record at any depth d = 14 + 16k. The intervening
cells and the first seven are blank. The record is

    1  X  Y  A  B′  ...

All further cells are unrestricted. Let T = 8k + 8. The two sensing
rays first select depth 8 when E is high and d otherwise. The
[previous distant read](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeek.md) describes the low branch. Both
branches now have an exact effect at depth d.

| Time | Relative depth | Value |
|---|---|---|
| T | d + 2 | R = Y XOR X |
| T | d + 3 | S = A XOR (E AND X) |
| T | d + 4 | B′ |
| T + 1 | d + 4 | B′ XOR (S OR R) |

Changing just the bit at depth 8 can therefore change a write
arbitrarily far away. For X = Y = 1 and A = B′ = 0 the switched
bit is copied to both S and the following target.

## Where the control comes from

Initially E is literal. All five inputs can be chosen independently
and the initial row has a finite patch on zero backgrounds. At
each positive multiple of 2,097,152 × 2^(3 + d + 4) ticks the
same five-bit operation recurs. At these launches E equals the
physical depth-six XOR answer from the preceding lower-level
read. The two prep choices for E have identical downstream cells.

The distant gate follows from a recurring westward phase and
return of the independent operands. After 8k ticks the five distant
cells have their original values. A fixed 19-cell calculation for
the last eight ticks suffices at every distance.

The recurrence restores these inputs. E alternates between
successive depth-eight visits. This still lacks a way for the
distant result to choose the next visit's source instruction.

## Verification

- [Phase](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWire.lean) and [two markers](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePair.lean)
  prove `control` and `front`.
- [Data](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireData.lean), [crossing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePacked.lean)
  and [gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireLogic.lean) prove `literal`, `crossing`
  and `gate`. The crossing table is kernel checked.
- [Board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireBoard.lean), [route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRoute.lean)
  and [physical linkage](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePhysical.lean) prove `onePin`,
  `selects`, `periodicGate` and `literalGate`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire.py) checks all 32 assignments at
  depths 14, 30, 1,022 and 16,382 and the single-pin pair at depth
  262,142. It samples each sensor through the first departure and
  the final writes on the initial launch. The [Python tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire.py)
  also vary the remaining tail.
