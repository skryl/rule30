# Repeated zero tests on independent words

A computed comparison can start a sequence of conditional writes.
Each step reads an arbitrary finite word U and a target bit Z.
The result is a physical cell that controls the next test.

```text
                  enable = C AND (U is all zero)
C ───► test U ────────────► write Z ───► C' = Z XOR enable
                                             │
                                             ▼
                                      test next word
```

The initial patch can contain any finite list of such records.
All words and targets are supplied before the run. No intermediate
enable or written result is supplied. The same patch executes the
sequence infinitely often on a timetable determined by its record
lengths and the chosen controller rank.

## How the records work

The [comparison and return](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSend.md) can launch a
four-cell control word directly or toggle a remote target first.
In the direct version the control C is the preceding comparison
with a rank-dependent fixed polarity. In the remote version C
also incorporates the old target by XOR. Only one initial cell
changes between the two choices of incoming control. The initial
exteriors are blank.

A station has two literal operands X and Y in a redundant packet
`X Y (X XOR Y) X Y`. It writes `Y XOR (C AND NOT X)`. Use
`(X, false)` for each input bit, then `(false, Z)` for the target.
The first high bit drops the enable. If there is no high bit,
the incoming control reaches Z. The newly written value at that
station is the input to the next record.

[Boot](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeBoot.lean) connects the earlier comparison to the
[existing packet layout](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerRead.lean).
[consume](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeRead.lean) proves that every unconsumed station
still has its original physical values on its eastward rays at
each split. [operands and execute](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeWrite.lean) identify
the actual destination and the use of the new control.
[toggle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeAction.lean) gives the exact condition for a
write to change the target at **any** record of the same run.
[repeated and enabled](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeSequence.lean) give the recurring
direct construction and its single-word special case.
[distance](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeRepeat.lean) gives arbitrarily long transfers
to the same layout.

## Limits and check

This is an unrestricted choice of finite word lengths **before**
initialization. It cannot test a growing word of unknown extent.
Each return restores the old operands. A written value is used
in the forward pass, with no proof that the changed record is
retained for the next pass. Feedback across passes and autonomous
extension of the record list are open.

The spacing is very large. Zero stations take four cells, one
takes twelve and two take 8,204. The native replay checks all
eight control and operand triples at epochs 64 and 128 for one
station. For the two-station test it starts at initialization and
checks the one-bit zero test, preserved target and write at ticks
4,096 and 4,100. The two-station check covers the first pass.
The recurrence for arbitrary lengths is proved in Lean.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_tape
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_tape
```
