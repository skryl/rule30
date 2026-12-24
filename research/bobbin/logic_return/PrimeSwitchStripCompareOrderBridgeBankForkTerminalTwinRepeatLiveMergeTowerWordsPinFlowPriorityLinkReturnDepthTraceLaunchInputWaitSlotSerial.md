# One active scan recognizes a finite ceiling

The 39-cell controller can have arbitrarily many overlapping scans.
A passive observer can nevertheless recognize **exactly when its
read addresses have a finite upper bound** by following just one
scan at a time. It never needs the rank, address, elapsed time,
number of missed launches or a list of generated depths.

A single input cell can change perpetual silence into a first alarm
arbitrarily late. This is an exact alarm for a particular property
of the [read schedule](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlot.md). No simulation of a
universal source machine has been identified with this property.

## The observer

Use an eastbound clock probe, one active westbound pair, and one
eastbound point marking the largest depth seen. All are passive.
The clock reads the [13-cell launch pattern](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch.md)
at the prescribed moving edge.

1. Start the pair at the first positive launch. Follow the two
   high cells west until one falls. If both fall on the same tick,
   choose the eastern one. Start the record point at the chosen
   cell and move it east one site per tick.
2. Ignore launches while scanning and for the single tick after
   the fall. At the next launch start a fresh pair. Remember one
   flag indicating whether it has already met the record point.
3. When this pair falls, test for coincidence of the chosen low
   with the record point. **Coincidence raises the alarm.**
   If the pair passed the point earlier, replace the record point
   at the chosen low. Also replace it if the eastern cell is now
   at the point and remains high while the western one falls.
   Otherwise keep the old point.
4. Repeat from step 2.

The point and the active pair can be arbitrarily far apart. The
observer uses moving positions and their coincidences. No detector
is written onto the Rule 30 row, and a fixed stationary word has
not been obtained.

## Why it works

A scan skipped while another is active can only have a strictly
shallower address. To see this, let the offset in launches be an
odd multiple of 2^i. If the blank seed's depth at rank i is at
least the active depth, the active scan and its first write finish
before that offset. Otherwise the skipped scan reads that smaller
rank-i depth. Thus the stored point always represents the true
maximum over all positive launches, including those ignored.

Every visit to a generated rank has a deeper read before it can
return to the same address. Such a visit cannot repeat the maximum.
A bounded orbit instead has one exceptional maximum address, and
it returns periodically. The second and every later positive
visit to it raises the alarm. This also explains why the observer
can discard overlapping starts even when recognizing equality.

## Arbitrarily late decisions

Write Dᵢ for the generated depth of rank i. The existing
[three-cell return theorem](../../../Rule30/TransitStrideTriple.lean)
gives Dᵢ₊₂ ≥ Dᵢ + 3. Among every two successive rank transitions
at least one skips an address.

Pick such a gap after Dᵢ. Compare the blank seed to the same seed
with one extra high at depth Dᵢ + 1. Let N = 2^i. All positive
launches before N read the same addresses and comparisons on the
two inputs. At N the two scans read Dᵢ and compute opposite
comparisons. At 2N one goes on to the next generated depth. The
other selects Dᵢ + 1. Its next visit there, at **launch 4N**, is
the first alarm. The blank seed stays silent forever.

| Added high at depth | Opposite comparisons at launch | Different addresses at next deeper read | First alarm tick |
|---|---:|---|---:|
| 9 | 2 | 10 or 9 | 65,541 |
| 11 | 4 | 12 or 11 | 131,078 |
| 13 | 8 | 14 or 13 | 262,151 |

The numerical examples are finite replays. The family and its lack
of a common delay bound follow from the Lean proofs.

## Verification

- [Serial](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerial.lean) proves the skip rule and the
  first eligible launch. [Point](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPoint.lean)
  gives the coincidence and replacement logic.
- [Record](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialRecord.lean), [Cover](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialCover.lean)
  and [Detect](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialDetect.lean) connect the single active
  scan to the maximum over all positive launches.
- [Signal](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialSignal.lean) and [Complete](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialComplete.lean)
  prove both directions for every finite western extension.
- [Gaps](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialGaps.lean), [Late](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialLate.lean),
  [One](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialOne.lean) and [Pair](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPair.lean)
  give the arbitrary delay and the opposite computed decisions.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial.py) samples every tick in a finite camera window.
  Its width and duration are replay limits only. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial`.
