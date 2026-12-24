# Passing a computed answer to independent conditional writes

A finite Rule 30 row can hold any finite sequence of four-bit records.
They arrive one after another at a moving gate. Each write supplies
the control for the next one, and every unread record survives.
The interval is sixteen ticks per instruction for any program length.

## The physical update

Write a record as (L, X, Y, A). L locks the target and A is its old
value. Define

    pass = NOT L AND [X = Y]
    answer = A XOR (incoming AND pass)

The first incoming bit E starts at site −56. At tick 16i the control
is at site −56 − 16i, followed westward by four zero cells and the
four literal bits L, X, Y, A. Four ticks later, four sites farther west,
the answer is visible. At tick 16(i + 1) that value controls the
next record. The [four-tick lemma](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentLiteral.lean) needs only the
control and these eight raw cells. The correction bits cannot affect
this answer.

Changing E changes the ith incoming control if and only if every
earlier record passes the difference. For example, with E high and
all lock and target bits low, the final answer tests equality of
two arbitrary words. A differing pair sets the running answer to zero.
A later nonzero target can restart the computation.

## Keeping the unread records

Each record compiles into eight [packets](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md), using 32 initial
cells. The first is 0000. The second is (L, X, Y, A XOR (L AND
[X = Y])). The other six are fixed.

    0110   0111   0110   0110   0110   0001

The ordinary packet encoder converts these to raw cells. At every
instruction boundary the next 32 cells give the same encoding of
that record, and the entire remaining interval holds the code of
the unread word. The encoder never needs any incoming answers.

The six fixed packets pass the answer through two inversions. They
also isolate the rest of the program from the current record. For
any fixed continuation, changing the first record can change only
the four literal sites −61 through −64 and the sixteen correction
sites −65 through −80. Every other initial cell agrees. At tick four
the **whole half-row west of the answer** agrees, including the
region beyond the program. This agreement holds at all later even
ticks on the same moving boundary. The pins U and E can also vary
without changing that half-row.

The isolation statement concerns the first record at launch.
Deeper instructions generally require joint encoding. The stored
data are read once per traversal. There is no general branch back
from a later instruction to an earlier one.

## Recurrence and verification

The same finite row repeats an m-instruction run on every positive
multiple of 2,097,152 × 2^(8 + 32m) ticks, starting in the east-moving
frame. Each time the [prior depth-six XOR](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDual.md) really
produces E from U and U XOR E. Both operands range independently.
The initial run has a literal E and the later guarantees use this
correlated preparation. The long return interval is separate from
the sixteen ticks between writes within a run.

- [Instruction semantics](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegment.lean), [packed calculation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentPacked.lean)
  and [compiler](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentCode.lean) prove `atStart`, `packet` and
  `readable` for arbitrary programs.
- [Common continuation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentCommon.lean) and [merging](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentMerge.lean)
  prove `isolated` and `allLater`. [Board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentBoard.lean)
  gives `localOnly`, `retained` and the finite preparation.
- [Physical evolution](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentPhysical.lean), [returns](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentReturn.lean)
  and [sensitivity](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentDifference.lean) give `physical`, `operands`,
  `compare` and `oneChange`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_segment.py) checks all 64 choices of the two
  pins and first record on two 64-instruction programs. One suffix
  passes the difference and the other blocks it at instruction 41.
  The replay checks the entire unread physical code at every packet
  and compares the whole potentially nonblank region west of the
  control after tick four. [Python tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_segment.py)
  also check the support of a changed record and the first write
  with no correction cells.
