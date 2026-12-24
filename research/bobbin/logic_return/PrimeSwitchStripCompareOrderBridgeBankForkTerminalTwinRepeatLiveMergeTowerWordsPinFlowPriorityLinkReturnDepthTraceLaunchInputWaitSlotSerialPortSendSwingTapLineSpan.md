# An alternating signal controls the read address and a write

On the [selector orbit](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGap.md), an earlier physical bit can
enable a controlled write and select a read at a later launch.
The earlier and later levels may be arbitrarily far apart.
The signal alternates autonomously. On the blank input the same
launch schedule includes reads to unbounded depths.

## A concrete link from depth six to eight

Start with the 61-cell seed whose only high data cell is B.
Let P = 8,388,608 ticks. On launches at (2n + 1)P the selected
depth is 6. Four ticks later the XOR answer on the depth-8 ray
is E. At (2n + 2)P the same ray again holds E.

1. If E is high the nearest marker is at 8. If E is low the read
   proceeds farther. On the blank seed the first two such reads
   go to 8 and 12.
2. Let X, Y, Z be the three cells immediately behind E on that
   launch. Two ticks later E, X and Y are restored and the target
   now holds Z XOR (E AND [X = Y]).

E changes on every visit. Both the exact transfer and the two-tick
gate hold for arbitrary initial cells from depth 8 westward.
Varying four initial cells covers all sixteen gate inputs on
any chosen visit. The blank-seed trace alone need not display
all the truth-table rows.

## General statement

Take any levels i < j. A launch occurs every Pⱼ = 2,097,152 × 2^j
ticks. At each positive multiple, the candidate at depth dⱼ is
either high or low. If high it is the first marker, and if low
a finite input has a strictly deeper one. The first dⱼ − 1 cells
are initially blank. The remaining western data are unrestricted.

Within the previous Pⱼ ticks, follow the **same candidate ray**
when the first or last level-i read produces its XOR. The sampled
bit predicts the later candidate up to a fixed polarity. The
earlier sample can be arbitrarily far back. Only when the
candidate is two cells behind the lower marker does this statement
specifically identify it as that marker's XOR answer.

For any k with 4k < dⱼ, the gate repeats k times at the later launch,
each time using the preceding target value. The four-input truth
table repeats on the same sixteen finite preparations after
sixteen visits. This proves arbitrarily long runs by choosing
the level first, with no runtime intervention. It does not
supply a general memory controller. The alternating enable has
a fixed schedule and repeated gates use the same operands.

## Verification

- [Signal](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSignal.lean) proves transfer and
  alternation. [During](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanDuring.lean) proves the
  first lower crossing suffices. [Route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanRoute.lean)
  proves `chooses` and `deep`.
- [Gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanGate.lean) proves the repeated operation.
  [Data](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanData.lean) proves the independent input
  family and recurrence. [Action](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanAction.lean)
  combines them in `arbitrary`.
- [Third](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanThird.lean) proves `output` and
  `direct` for the actual depth-6 XOR controlling depth 8.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span.py) checks all sixteen gate inputs at depth 5
  and the depth-8 operation twice, using earlier samples from
  depths 1 and 6. Run `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span`
  after building `orbit_fast`.
