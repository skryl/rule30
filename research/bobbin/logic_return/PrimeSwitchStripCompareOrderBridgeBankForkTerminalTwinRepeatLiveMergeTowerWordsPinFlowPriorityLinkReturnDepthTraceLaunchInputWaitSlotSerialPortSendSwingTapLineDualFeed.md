# A finite row supplies an endless comparison stream

The [packet reader](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md) can run forever on one finite input.
Two raw bits X and Y supply a repeated four-bit packet that carries
their equality and both operands. A separate bit E can change every
answer along the stream. The same preparation also supports
arbitrarily long later runs with E supplied by the [depth-six
XOR](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDual.md).

## First run

After the high B cell the sixteen preparations read

    0 0 0 0 0 0 U E 0 0 0 0 0 1 X Y [zeros forever]

The four literal inputs vary independently. At tick 6, site −62 holds
the first answer. Every two ticks the next answer appears two sites
farther west. At step i, the four cells immediately west of the answer
hold the packet (0, [X = Y], X, Y). The physical update gives

    C(0)   = E AND X AND Y
    C(i+1) = Y AND NOT C(i)

Indeed, at every step the entire remaining western row is the same
eight-bit code followed by zeros. Counting from the least significant
bit at the near end, the codes for XY = 00, 01, 10, 11 are 50, 200,
100 and 222. The decoder maps each to the constant infinite packet
sequence. No rewriting or external injection is needed.

At every fourth tick from tick 6 the output again reads E AND X AND Y.
Each of these sites after the first was blank at tick zero. Changing
only E changes every answer exactly when X and Y are both high. This
law holds for either value of U, even though U can change which
marker the selector finds.

## Later runs

For any packet count m the same row repeats this behavior through m
steps at all positive multiples of 2,097,152 × 2^(20 + 4m) ticks.
Read each launch in the east-moving frame. The first 4(m − i) raw
cells of the remaining code are guaranteed at step i through step m.
Exactly 8,388,608 ticks before a launch the depth-six marker has
operands U and V = U XOR E. After four ticks it writes their XOR.
That result reappears as the E input at launch, for all four operand
pairs across the preparations.

The infinite first run uses a literal E. At positive launches the
proved run lengths grow with the spacing between launches. Selecting
U and V in advance requires preparing E = U XOR V. The repeated
packet and alternating or constant answers have finite state.
This leaves open a changing program and feedback from arbitrary
stored data.

## Verification

- [Layout](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeed.lean), [two-tick invariant](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedSupply.lean) and
  [physical step](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedPhysical.lean) prove `onePin`, `history`,
  `supply` and `step`.
- [Infinite word](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedWord.lean) proves `infinite`, `repeated`
  and `fresh`. [Finite agreement](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedPrefix.lean),
  [returns](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedReturn.lean) and [comparison](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedCompare.lean)
  prove `operands`, `endless`, `positive` and `feedThrough`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_feed.py) checks all sixteen preparations
  through 4,096 packets, comparing each answer and the eight raw
  cells supplying the next packets. The [Python tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_feed.py)
  independently check the first 64 packets, launch markers and
  the single changed input site.
