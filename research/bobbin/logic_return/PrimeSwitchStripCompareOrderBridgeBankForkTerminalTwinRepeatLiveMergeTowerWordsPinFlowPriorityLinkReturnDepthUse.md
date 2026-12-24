# A generated record selects two successive writes

The first [generated record](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md) of the A = B = 0 controller
selects a write on X and sets the timing of a subsequent write on Y.
Both results become inputs to later operations. The original 39-cell
seed with blank exteriors already exhibits the entire sequence.

## Layout and operation

Use sites −36 through 12 in this order. The western extension is
arbitrary. All sites to the east are zero.

~~~text
YXUM 000000 11 000000 01 000000 01 000000 11 0010110011111
~~~

Set M = 0 to generate the record on the next epoch. U, X and Y
may be chosen separately. At tick S = 8192n measure M, U, X, Y at
sites S − 33, S − 34, S − 35 and S − 36. All fixed cells of the
word have returned at those same offsets. Each epoch performs

~~~text
M' = NOT M
U' = U XOR (NOT M)
X' = X XOR U
Y' = Y XOR M XOR X
~~~

In particular the marker M is present at every odd epoch. The
payload U alternates between these visits. X starts each such visit
at the same value, the XOR of its initial bit and the initial U.
The update of X therefore alternates between holding and flipping.

## Two individual local gates

Follow all four cells east at speed one. At an odd epoch write Q for
the current U.

1. The marker stays high for four ticks. At tick S + 4 it first drops
   and the local triple in physical order is X, Q, 0. At S + 5 the
   Rule 30 gate writes X XOR Q to the moving X. This exact bit is
   present in X at the next epoch. The adjacent comparison cell
   independently reads Q at S + 5.
2. At the next epoch the guard on Y is U. It first goes low at
   offset 0 for Q = 0 or offset 4 for Q = 1. At that instant the
   triple is the old Y for this epoch, the previously written X,
   and zero. The next tick writes Y XOR X to the moving Y. This
   result also equals its value at the following epoch.

Changing only the initial X reverses the input to the second gate
at every visit, while the old Y and the gate timing are unchanged.
On the original all-zero extension the odd visits start with X low.
The two gates therefore copy Q to X and then toggle Y exactly when
Q is high.

## Verification and limits

- [Use](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUse.lean) checks a packed parallel simulation in
  the kernel. [Pins](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUsePins.lean) proves the four-bit
  equations for all epochs.
- [Read](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRead.lean) connects the generated record to
  the earlier Priority comparison. [Phase](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUsePhase.lean)
  proves the payload alternation. [Target](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseTarget.lean)
  proves the shared old target and independent change of X.
- [Local](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseLocal.lean) identifies the actual triples and
  first unmasked gates. [Route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRoute.lean) links those
  writes across epochs and specializes to the original seed.
- Run [the physical replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use` to check all
  16 starting assignments through six epochs and the blank extension
  through twelve.

The computed data and the physical release times have a finite periodic
description. The controller still lacks arbitrary address selection.
The unbounded-depth result alone does not imply that the two particular
write equations above persist unchanged farther west.
