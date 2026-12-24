# One comparison determines the largest address

At a depth-8 read of the [39-cell controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.md),
the physical comparison tells whether this run will ever read depth 9.
For finite western input it also tells whether any read will go farther.

| Comparison at depth 8 | Depth 9 | Depth 10 or farther |
|---|---|---|
| High | Read repeatedly | Never read |
| Low | Never read | Reached, then revisited |

The same comparison level occurs every time this run reads depth 8.
A depth-7 write can supply the comparison operand. Start with depths
1 through 7 blank, independent input bits U and X at depths 8 and 9,
and arbitrary additional data from depth 10 westward. The depth-8
comparison is **X XOR U**.

The transfer can be followed on actual cells. Within each pair of odd
launches, one depth-7 comparison is high. At that launch, the incoming X
at relative tick 4 is the XOR of the two initial inputs. Tick 5 writes
its complement. The next launch reads depth 8 with that written bit as
its payload and computes the XOR again. A high result therefore fixes
the maximum depth at 9. A low result excludes depth 9, and the first
deeper choice can reach a different maximum.

## All western inputs

Let Dᵢ be the blank seed's first occupied depth at launch 2^i.
The list starts 7, 8, 10, 12. It increases strictly. The
[waiting-time dichotomy](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbit.md) now has a precise
description in terms of read addresses.

- **Unbounded waiting times.** The set of addresses read is the entire
  list of generated depths Dᵢ.
- **Bounded waiting times.** There is exactly one read address M outside
  the list. All generated depths below M are read, and M is the largest
  address ever read.

For any address d that occurs, take k to be the first rank with Dₖ > d.
All visits occur in exactly one residue class modulo 2^k. The comparison
at successive visits is either fixed or alternating. For a generated
address Dᵢ, it alternates exactly when Dᵢ₊₁ = Dᵢ + 1.

If a gap follows Dᵢ, the comparison at Dᵢ chooses whether the first
deeper read stops at Dᵢ + 1. If so, that address is the maximum M.
Otherwise no launch reads Dᵢ + 1. This is an exact branch at arbitrary
ranks with a gap. No assumption is made about how often gaps occur.

## Scope and checks

These theorems describe the same physical controller with different
western inputs. The address schedule and the comparison recurrence
significantly restrict its use for programmable control. Recognizing
that an arbitrary address is outside the generated list may require
a large external calculation. The classification supplies neither
a local halt signal nor an instruction that can change the bound
within one run.

- [Slot](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlot.lean) and [Return](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotReturn.lean)
  give the exact return interval.
- [Cap](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotCap.lean) and [Visits](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotVisits.lean)
  prove the classification and the phase of every visited address.
- [Payload](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotPayload.lean) and [Gap](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotGap.lean)
  give the comparison recurrence.
- [Branch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotBranch.lean) and [Pass](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotPass.lean)
  tie the comparison to the maximum address.
- [Nine](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotNine.lean) proves the two-input operation,
  including the depth-7 write and next physical comparison.
- [Native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot.py) checks both literal payloads at
  depths 1 to 9 and all eight settings of U, X and a third bit.
  Run `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot`.
