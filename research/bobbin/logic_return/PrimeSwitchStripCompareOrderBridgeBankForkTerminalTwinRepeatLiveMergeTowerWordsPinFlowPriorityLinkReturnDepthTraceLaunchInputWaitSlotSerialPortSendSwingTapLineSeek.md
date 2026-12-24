# A selected XOR starts a packet computation

An earlier [depth-six answer](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep.md) can send the physical read to
a distant marker. The two bits at that marker then supply an XOR,
which drives a new write into independently loaded data. A spacing
condition lets an arbitrarily long finite [packet stream](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md)
work with its original launch code intact at the answer tick.

## Literal operation

Use relative depth d behind the high B cell. Leave the first d − 1
cells blank and start the record at d in the following order.

    1  X  Y  A  B'  C  D  ...

The first two sensing rays find the marker after ⌈d/2⌉ ticks.
At T = ⌈d/2⌉ + 1 the site at depth d + 2 holds R = X XOR Y.

- If T is divisible by 8, A and B′ are still the two original literal
  bits. At T + 1 the second of them is B′ XOR (A OR R).
- If T is divisible by 32, the first four literal bits following Y
  are intact. At T + 2 the fourth becomes
  D XOR ((A OR R) AND [B′ = C]).

For example, d = 61 gives T = 32. No initial cell in A through D
needs correction for the values of X or Y. These claims also hold
on every larger interval with the same divisibility.

## An arbitrary number of packets

For m packets use T divisible by 2^(4m + 1). Depths 2T − 3 and
2T − 2 both work. This sufficient spacing grows exponentially
with the chosen word length. The packets occupy just 4m cells
after Y. Place the usual packet code there, independently of X
and Y. All 4m cells have exactly their launch values at T.

Starting with R, each packet consumes the previous result and
updates its fourth bit. At T + 2i the entire unread interval is
exactly the code for the remaining m − i packets.
With packets (0, P, P, W), the next answer is the previous
answer XOR W. Each W is independent. Changing only X in the
initial row changes every revised answer through this arbitrarily
long chain, on every stated return.

The proof tracks the whole western suffix up to T by comparison
with the evolution
of a row whose selected marker is permanently high. That row is a
proof device only. The physical row evolves by Rule 30 alone.

## Recurrence and limits

On the depth-eight selector seed, put the marker beyond depth eight.
The same record is read at every positive multiple of
2,097,152 × 2^(3 + d + 4m) ticks, as well as initially. At each such
return an earlier depth-six XOR is low, so depth eight is skipped.
The next depth-six XOR is high and the following address is eight.
The return bound is very large. Between returns the entire word
continues its reversible evolution.

This shows a computed selection followed by another computed
control and data-dependent writes. The selected address is prepared
by the initial gap. Repetition on the stated schedule restores the
original record. We still need general control using revised records
on later passes, without requiring a return to the original input.

## Verification

- [Comparison](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeek.lean) and [clearance](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekClear.lean)
  prove `free` and `restored`. [Literal gates](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekPulse.lean)
  give `update` and `command`.
- [Stream](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekStream.lean) and [layout](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekLoad.lean)
  give `stage`, `next` and `armed`.
- [Clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekClock.lean) and [launch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekLaunch.lean)
  give `relaunch`, `launch` and `any`. [Chain](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekChain.lean)
  proves `pinOnly`, `exactValue` and `propagation`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek.py) checks both sensing rays at
  every tick through the first departure, the launch XOR and every
  unread interval through four packets at depth 262,142. These
  finite checks start with a prepared launch. The very long
  recurrence follows from Lean. The [unit tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek.py)
  also cover all first-packet inputs for both parities of depth.
