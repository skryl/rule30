# Both XOR operands are independent

The [earlier depth-six XOR](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep.md) can now start from two literal
input bits. The result controls a later [packet sweep](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md) along
with the retained first operand. Allowing the depth-seven pin to be
high matters. It gives all four pairs of XOR inputs and changes the
subsequent address selection.

## One row

Keep the high B selector and start the first data cells behind B with

    0 0 0 0 0 1 U V [arbitrary data]

Only U and V vary between the four preparations for any chosen data.
Let P = 8,388,608 ticks.

| Tick | Physical operation |
|---|---|
| 0 | The selected marker at depth 6 has operands U and V. |
| 4 | Its target at depth 8 reads E = U XOR V. |
| P | The four sites at depths 5 through 8 hold 0, 0, U, E. |
| P + 2 | A whole packet sweep has used this four-bit inlet. |
| 2P | The depth-six marker has returned with U and NOT V. |

The same laws hold on every round, with V alternating. These are
observations on the east-moving frame of one ordinary Rule 30 row.
At the intermediate launch, a high U gives priority to depth seven.
When U is low the selector can reach depth eight or farther.

## What the packet receives

Write the first packet as (A, B′, C, D) at the intermediate launch.
Its four revised bits are

    A
    B′ XOR (U AND [E = A])
    C  XOR ((U OR E) AND [A = B′])
    D  XOR ((A OR E) AND [B′ = C])

Every revised packet controls the next one. Across the same family
of inputs with 4m extra literal cells, every m-packet word occurs
once at any chosen intermediate launch for either value of each
XOR input. Which raw data yield a specified word may depend on the
launch and operands. The dynamics require no runtime corrections.

The computation recurs indefinitely and the later sweep includes
every downstream cell. In this frame the clock and the two pins
cannot depend on the downstream data, so the input stream still
lacks a general feedback path.

## Verification

- [Comparison lanes](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDual.lean) and [history](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualHistory.lean)
  prove a second kernel-checked calculation with the pin at depth
  seven high, using the [earlier packed proof](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGap.md) for the low case.
- [Toggle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualToggle.lean), [written](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualWritten.lean)
  and [high](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualHigh.lean) establish `full`, `live`,
  `enters` and `cycle`.
- [Board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualBoard.lean), [action](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualAction.lean)
  and [family](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFamily.lean) give `forever`,
  `every` and the unique assignments. [Words](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualWords.lean)
  proves `arbitrary` and `firstPacket`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual.py) follows the four pairs with
  the same 64 downstream cells for four rounds each, comparing
  all 16 packets after the sweep. The [Python tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual.py)
  cover the 64 launch assignments directly.
