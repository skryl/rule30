# A comparison sends a write to a common remote target

A computed comparison can choose a near or a far read while
controlling a write at the **same far site on both branches**.
An arbitrary number of following bits are present there in their
original literal form. The rewritten bit becomes a control on the
next tick. A second gate uses that update one tick later.

The two runs differ initially at just one ordinary cell. The
distances and the recurring schedule are independent of this bit,
the old target and every following operand.

## Layout and operation

Take any generated depth d on the [39-cell controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.md).
Write M = d + 1 and H = M + 2p. At initialization put the literal
control V at M and a word starting at H. Call its bits B, U, X,
Y, Z and so on. Leave the other western cells blank. Choose the
transit time p to protect the desired number of following cells.

```text
east                                            west
controller   0 … 0   V   0 … 0   B   U   X   Y   Z   …
                    M           H
```

At an earlier read of depth d, the comparison is computed on the
eastbound ray M. At the subsequent reset that ray contains the
comparison XOR a fixed rank-dependent polarity, which equals V.
Opposite controls give opposite values on this ray at every tick.
The new launch reads M if V is high. If V is low, it reaches H
when B is high and goes still farther when B is low.

From this reset, follow the westbound path starting at M. It
carries V on every tick before reaching H. Meanwhile B is unchanged
on its eastbound ray. On arrival and the next two ticks, ordinary
Rule 30 computes

```text
time p       H      R  = B XOR V
time p + 1   H + 2  X′ = X XOR (U OR R)
time p + 2   H + 4  Z′ = Z XOR ((X XOR X′) AND [X = Y])
```

At time p the entire protected word after B is still available,
including U, X, Y and Z when four cells are protected. These are
literal initial data on their original eastbound rays. No correction
bits or precomputed intermediates are placed in the gap.

## Spacing and limitations

For n following bits, a positive multiple of 2^n ticks always works.
A shorter family protects 2 + 3k bits in 2 × 4^k ticks. In particular
two ticks protect U and X, and eight ticks protect at least four
following bits. This bound uses the [three-cell return theorem](../../../Rule30/TransitStrideTriple.lean).

The displayed operations recur indefinitely on the same row. The
proof uses returns of the whole initial prefix through H + n. Its
general timing bound can be very large. The code also works at any
earlier verified return with the required source marker. Recurrence
restores the **old** target and operands. The construction does not
yet retain the newly written values as the next cycle's logical
memory. The comparison at the scheduled visits represents the same
literal V up to polarity.

## Checks

- [Send](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSend.lean), [Travel](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTravel.lean)
  and [Space](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSpace.lean) prove the propagation,
  protected operands and spacing bounds.
- [Clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendClock.lean) and [Deliver](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendDeliver.lean)
  give the common schedule. [Address](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendAddress.lean)
  relates its control to the read location.
- [Operate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendOperate.lean), [Board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendBoard.lean)
  and [Program](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendProgram.lean) prove the physical
  writes for all literal inputs. [Wire](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendWire.lean)
  tracks both paths.
- [Native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send.py) checks d = 7. It verifies all 16
  cases with three destination bits and a control at reset launches 32 and
  64, then all 64 cases with five destination bits and a control at launch
  1024. It directly checks the earlier marker, the entire comparison
  path to reset, the returned prefix and every tick of the transfer.
  These reset times come from finite observations. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send`.
