# A distant comparison controls a stream of writes

The [remote Toffoli](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWire.md) can use the leading edge of its
signal to start a [packet stream](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md). Changing one bit at
depth eight can change every subsequent write in the chain.
An independent remote test decides whether it does so.

## Layout

Keep the first seven depths behind the high B blank. At depth
8 put E. Leave the gap to the next marker blank and place

    1 X Y 0 C 1 0 0 0 1 A [packet code]

starting at depth d = 1,024 × (h + 1) − 2. Capital letters
are independent literal inputs. In particular, C is a variable
comparison bit. T = 512 × (h + 1) is the answer tick.

The address read is shallow when E is high and goes to d when
E is low. On both branches these physical results hold at T.

| Relative depth | Result |
|---|---|
| d + 2 | Y XOR X |
| d + 3 | E AND X |
| d + 4 | C |
| d + 10 | A XOR (E AND X AND [Y = C]) |

The last result lies on the leftmost ray a change at E can reach.
It is the incoming control for the next packet. Both the comparison
and the write are autonomous. No external reader supplies their values.

## Preserving the downstream data

For m packets choose h + 1 divisible by 16^m. One simple choice
is h = 16^m − 1. The first 4m cells immediately after the target
then have their original launch values at T. Any packet code
works identically for every control assignment. This sufficient
distance grows exponentially in the chosen count.

Each packet receives the previous result and revises its last
cell. The unread suffix always has the expected remaining code.
For a packet (0, V, V, W), the next result is the previous
result XOR W. Each W is independent. In a chain of such packets,
toggling E changes every result exactly when X is high and Y = C.

## Recurrence and limits

On the finite selector layout, positive multiples of
2,097,152 × 2^(3 + d + 10 + 4m) ticks restore the entire launch
interval. At each of those launches E equals the earlier physical
depth-six XOR. These returns prove indefinite reuse of the original
record. They do not yet give a loop that writes the next record
back toward the controller or arbitrarily chooses new instructions.

## Verification

- [History](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayHistory.lean), [packed calculation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayPacked.lean)
  and [edge](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayEdge.lean) prove `remote` by reducing the
  distant crossing to a 504-tick comparison followed by eight ticks
  in the actual interaction.
- [Stream](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayStream.lean), [board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayBoard.lean)
  and [load](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayLoad.lean) establish `intact`, `ready`,
  `pinOnly` and `aligned`.
- [Return](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayReturn.lean), [physical operation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayPhysical.lean)
  and [comparison](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayCompare.lean) prove `all` and `compare`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire_relay.py) covers all 32 literal assignments
  at d = 1,022 and 16,382, plus passing and blocking cases with two
  packets at d = 262,142. The [Python tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire_relay.py)
  exercise the gate and the first packet independently. The long
  recurrence is proved in Lean and these replays use the initial launch.
