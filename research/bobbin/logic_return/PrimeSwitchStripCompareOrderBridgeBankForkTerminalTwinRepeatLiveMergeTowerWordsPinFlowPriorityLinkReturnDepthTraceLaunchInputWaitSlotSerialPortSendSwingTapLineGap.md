# One bit selects between two recurring memory operations

Two finite Rule 30 inputs differ only at site −55. At the same
sequence of launches, one reads and writes at **unbounded depths**.
The other repeatedly uses depth 7 with alternating operands. On
both rows, an earlier XOR answer becomes the next command and
selects the operation. This holds for arbitrarily late launches.

## Where to look

Begin with the [selector](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLine.md) at W = K = C = 0 and B = 1.
Its fixed 58-cell word and three cells through B occupy −48 to 12.
Keep the next six sites west of B blank and put p at −55.
The following timing holds for any data west of p.

Let P = 4,194,304 ticks. For every n starting at zero, follow
the ray at physical site t − 55.

| Launch | Depth | What happens |
|---|---:|---|
| (4n + 1)P | 5 | Four ticks later this ray holds an XOR answer equal to p. |
| (4n + 2)P | 6 | Four ticks later the ray holds the next command, again p. |
| (4n + 4)P | 7 or deeper | The read selects depth 7 exactly if that command is high. |

The pin is set only in the initial patch. Both returned values have
the same raw polarity. They trace one recurring input, so this mode
choice alone does not implement a changing instruction stream.

### High pin

At even and odd n within each pair the depth-7 payloads are opposite.
The next commands are opposite too. Each read XORs its payload into
the following cell. The blank-tail example below shows the first
two operations.

### Low pin

On the blank tail the selected depths increase without bound along
a subsequence. For **every** k and m starting at zero, take
n = 2^k × (2m + 1) − 1. The selected depth is d₍₃₊ₖ₎, at least 8 + k.
On these very launches the otherwise identical high-pin row uses
depth 7. For either pin the selected read XORs two cells at the
chosen location.

Fix any k. The whole input beyond d₍₃₊ₖ₎ can vary without changing
those addresses. For k positive, three literal cells behind that
marker suffice to vary the remote command, XOR answer and old
second target independently at a chosen visit. All eight triples
recur, each on its own input. With the high pin these changes
leave the near operation's cells unchanged at all times.

| Third launch tick | Low pin, blank tail | High pin, blank tail |
|---:|---|---|
| 16,777,216 | Depth 8, XOR 0 into 1 | Depth 7, XOR 1 into 0 |
| 33,554,432 | Depth 12, XOR 0 into 1 | Depth 7, XOR 0 into 0 |

## A restriction on successive choices

The first two computed outputs at any fixed generated level repeat
after two visits, even if the entire tail beyond the marker changes
between initial preparations. For a gap of one, a given command
always has the same XOR answer on that row. Two successive unit
gaps are impossible. For a gap larger than two, both outputs are
constant. A **two-site gap** lets the XOR answer alternate while
the command stays fixed. The example uses generated depths 5, 6
and 8, so the two-site gap supplies this variation.

## Verification

- [Gap](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGap.lean) applies
  [the adjacent-column restriction](../../../Rule30/CouplerStripeRiseLimitMask.lean)
  to exclude consecutive unit gaps. [Cancel](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapCancel.lean)
  and [Relative](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRelative.lean) prove the constant
  differences between the traces on arbitrary tails.
  [Hold](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapHold.lean) proves `sameChoice` and `far`.
  [Alternate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapAlternate.lean) proves `phase` and
  `alternate` for gaps of two.
- [Pulse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapPulse.lean) checks 1,024 lanes of
  16,384 ticks using the Lean kernel.
  [Projection](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapProjection.lean) proves the lanes
  form one history, starting from the stated input.
  [Ranks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRanks.lean) proves depths 5, 6 and 8.
- [Transmit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapTransmit.lean) and
  [Mode](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapMode.lean) link the earlier writes
  to the next search. [Visible](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapVisible.lean)
  proves the exact times and polarities in `timing`.
  [Route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRoute.lean) proves `switched` and
  `distinct` for every k and m.
  [Arbitrary](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapArbitrary.lean) proves `independent`.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_gap.py) checks the displayed finite traces and
  a second pair with a nonempty tail. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_gap` after
  building `orbit_fast`.

The observations follow moving sites. The deeper information does
not return to the original mode pin, and the proof does not yet
supply a universal program or a read head handling every launch.
