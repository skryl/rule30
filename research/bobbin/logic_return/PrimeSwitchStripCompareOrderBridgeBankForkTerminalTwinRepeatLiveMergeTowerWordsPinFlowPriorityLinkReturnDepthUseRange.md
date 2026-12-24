# Two conditional writes at unbounded generated depths

Every [generated marker](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md) reaches a circuit that performs
two consecutive writes at one physical site. The second write uses
the computed result of the first and a simultaneous comparison.

This works at every rank on one 39-cell seed. It also works with
arbitrary memory to the west of each selected marker. Changing just
three initial bits there gives every possible input triple at every
visit. There are no interventions during a run.

## Physical cells and timing

Fix a rank, with epoch duration P and first generated depth d as in
[the depth proof](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md). Let S be any odd multiple of P.
Set T = ⌈d/2⌉ and J = S − T − 26 + (d mod 2).

At tick S, in the east-moving frame, call the bits at depths d + 1
and d + 2 the payload U and first target X. The marker at depth d
is high. It stays high for T ticks as it moves east, complementing
both U and X once per tick. At T their common polarity cancels in
the XOR. One tick later that answer and the comparison feed directly
into the next write.

Let U* and X* denote U and X after T inversions. Let C be the
equality of U* and the parity of d. Y is the actual old second target
at tick S + T + 1.

| Tick | Site J − 2 | Site J − 1 | Site J |
| --- | --- | --- | --- |
| S + T | X* | U* | 0 |
| S + T + 1 | Y | X XOR U | C |
| S + T + 2 | | Y XOR ((X XOR U) OR C) | |

When C is low, the first result controls whether to flip Y. When C
is high, Y flips regardless of that result.

## Independent inputs

Hold the whole row fixed except for the initial bits at sites
−26 − d − i for i = 1, 2, 3. Run all eight literal assignments.
At each visit the middle row of the table takes all eight values
exactly once. This holds with any common western extension.
It does not require choosing the inputs according to a later result.

The reason is that each right-going path XORs its old bit with
a function of two paths farther east. At any fixed time, varying one
starting bit therefore reverses its own path and leaves every path
farther east unchanged. This argument also works for any finite
number of neighbouring data cells measured at different times.

## Verification and limits

- [Range](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRange.lean) proves the marker is unaffected by
  arbitrary western data. [Write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeWrite.lean) proves
  the first result, comparison and second write.
- [Pins](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangePins.lean) proves that every tuple occurs exactly
  once for an arbitrary finite observation schedule. [Live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeLive.lean)
  specializes the result to U, X and Y.
- [Site](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeSite.lean) identifies the actual physical gates.
  [Branch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeBranch.lean) proves the full set of cases at
  arbitrarily deep markers.
- Run [the physical replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use_range.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use_range`. It checks eight
  inputs at each of six controller and depth settings, including
  repeated reads and the original blank extension.

The deeper writes occur without a request from outside Rule 30.
The observer still selects the rank and epoch to examine. The theorem
does not show that an arbitrary result survives intact until the next
visit at every depth. [The first record](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUse.md) has an additional
return proof for its two specific targets.
