# Every finite word of hold and flip decisions on one orbit

Start the [39-cell controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md) once. Follow the same two
adjacent west-moving receivers from each epoch boundary. The first
k selected gate decisions give every possible k-bit word exactly
once in every block of 2^k consecutive starting epochs. The same
is true separately of the values written by these gates.

There are no input choices between visits. Even after requiring
an arbitrarily long common history near the controller, every finite
pattern of later decisions occurs among the matching visits.

## Where the words are written

At epoch n let S = 8192n. Follow physical sites S − t − 26 and
S − t − 25 at tick S + t. For rank i, use the first generated depth
d at tick 8192 × 2^i. The selected write is at t = ⌈d/2⌉, on the
first site for even d and the second site for odd d. Compare the new
value with the previous tick at that same physical position. Record
zero for holding and one for flipping.

For A = B = 0 the first four depths are 7, 8, 10 and 12. The first
two writes occur side by side at offset 4. The other two occur at
offsets 5 and 6. Here are the four decisions as a hexadecimal digit,
with the first decision in the least significant bit.

~~~text
Epoch      0 1 2 3 4 5 6 7 8 9 A B C D E F
Decisions  E 5 C 3 2 9 8 F 6 D 4 B A 1 0 7
Values     F 6 9 0 B 2 5 C 7 E 1 8 3 A D 4
~~~

The finite replay illustrates the all-width statement. It does not
supply the proof.

## Why the choices are independent

Compare epochs n and n + 2^i. Their right-moving memory first differs
at the depth for rank i, regardless of n. The difference moves toward
the receiver. All earlier observations on both sites agree. At the
selected gate only the left input changes. The old cell and its right
neighbour agree. This reverses both the written bit and the hold/flip
decision, and leaves every lower rank unchanged.

Induction gives every word. Each rank has exactly the binary period
needed to add one new digit. Two starting epochs have the same k-bit
word if and only if they are congruent modulo 2^k.

The raw two-cell traces can also be compared without selecting ranks
during the run. Through relative tick T they agree exactly when the
starting epochs are congruent modulo 2^k, where k is the number of
depths at most 2T. This k grows without bound.

## Verification and scope

- [Trace](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTrace.lean) computes the depths by bounded scans.
  [Shift](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceShift.lean) proves the arrival and local change.
- [Words](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceWords.lean), [Gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceGate.lean) and
  [Period](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTracePeriod.lean) prove completeness, uniqueness,
  the physical decision and its period.
- [Single](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceSingle.lean) gives a subsequence of strictly
  increasing offsets always on one of the two moving sites that still
  realizes every word arbitrarily late. This part uses an existence
  argument. It does not specify which site works.
- [Continue](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceContinue.lean) proves the arbitrary common
  history result. [Window](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceWindow.lean) proves the
  complete two-cell trace criterion.
- Run [the replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace`. It checks all
  four controller settings at 17 starting epochs, with the local
  triples and the raw trace criterion.

These words occur on a generated binary counter. The selected cells
may be sparse in time and are observed at positions relative to the
moving edge. The proof supplies neither a program choosing its desired
word nor a mechanism for acting on an arbitrary decoded word as an
instruction. It establishes no general halt signal.
