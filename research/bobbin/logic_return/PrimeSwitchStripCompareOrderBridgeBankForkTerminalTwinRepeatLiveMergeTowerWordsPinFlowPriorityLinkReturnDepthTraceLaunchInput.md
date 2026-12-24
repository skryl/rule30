# A comparison selects the next read address

On the unmodified [39-cell seed](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch.md) a new comparison bit
chooses between two branches on the very next launch. In one branch
the previous X result is read as the new payload. In the other branch
the search continues farther into generated memory. No input cell is
changed during the run.

## The original orbit

At every odd launch the selected depth is 7. Let C be the comparison
computed five ticks later. The following launch reads

- **Depth 8 when C is high.** Its payload is the X result of the
  preceding write.
- **Depth 10 or deeper when C is low.** These choices include
  arbitrarily large depths.

Both cases recur. On this seed the odd-launch C alternates, and
the old X is low on all those visits. Launches are 8192 ticks apart.
The first four reads start at ticks 8192, 16384, 24576 and 32768 and
reach depths 7, 8, 7 and 10.

## An independent input can change the selected address

For any generated rank k, let P = 8192 × 2^k and let d be the rank's
depth on the original seed. Place a marker at depth d in the initial
row and an independent payload at d + 1, keeping depths 1 through
d − 1 blank. The half-row beyond the payload may hold other data.
At a launch with this marker arrangement the two local writes finish
within P ticks.

At the launch P ticks later, all depths through d are blank. The bit
at depth d + 1 is the computed comparison XOR a fixed polarity that
depends only on k. Thus the next read either uses depth d + 1 or
passes it. For k > 0 there are intervening launches. The choice here
refers to the launch P ticks after the first one.

Take two finite initial rows with the same marker and opposite literal
payloads on otherwise blank memory. The payload paths have opposite
values on every tick, including at the actual comparison and at the
later candidate marker. One trajectory reads depth d + 1 while the
other reads farther. The same test recurs arbitrarily late on the
same two rows. The chosen rank may be arbitrarily large.

## Why the clock still works

The 13-cell launch word is independent of all data west of the
controller. A finite western extension has a leftmost one. That one
continues moving west, so some nonempty record is available at every
positive launch. The first low of the same two-cell receiver identifies
the nearest occupied depth on each launch.

## Checks and limits

- [Input](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.lean) and [Read](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputRead.lean)
  extend the launch and receiver to arbitrary western extensions.
  [Timing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputTiming.lean) bounds the write times.
- [Branch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputBranch.lean) proves transfer of the comparison
  to the candidate marker. [Select](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputSelect.lean) gives the
  precise address criterion. [Pins](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputPins.lean) and
  [Pair](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputPair.lean) prove recurrence of the input test.
- [Generated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputGenerated.lean) follows the new X into the
  next memory read. [Dynamic](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputDynamic.lean) proves both
  branches on the original seed, including unbounded depths.
- Run [the physical replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input` to compare the
  two literal rows at five ranks and follow the unmodified seed.

The edge clock ignores the answers, and the current k = 0 branch
alternates on the unmodified seed. A computation that can request
arbitrary addresses, preserve a full logical tape and execute a
universal instruction set remains open.
