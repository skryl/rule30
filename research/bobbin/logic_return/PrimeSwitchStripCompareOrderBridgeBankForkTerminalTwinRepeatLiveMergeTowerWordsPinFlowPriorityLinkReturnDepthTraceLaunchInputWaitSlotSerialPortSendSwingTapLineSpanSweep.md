# Alternating XOR control of an entire packet stream

The [earlier physical XOR](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpan.md) now selects the inlet of a
[reversible packet sweep](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md). All arbitrarily distant suffixes
have an exact logical state through the long intervals between visits.
This is a one-way reversible stream. Data farther down the stream
still cannot steer its inlet.

## The depth-six to depth-eight link

Use the B-high selector seed and leave depths 1 through 7 blank.
Put one enable bit at depth 8 and four cells per logical packet
immediately after it. The encoder is independent of the enable.
A finite word uses zeros beyond the last packet.

At tick (2n + 1) × 8,388,608 the depth-six reader starts. Its
answer E appears four ticks later. At tick (2n + 2) × 8,388,608
the depth-eight candidate equals E. A one selects depth eight
and a zero sends the reader deeper. At the same time the four
cells ending at that candidate hold 000E.

Two ticks later the complete word is one sweep of the previous
word with this inlet. At every packet, the four revised bits are
the control of the next packet. This whole-word update refers
to the moving packet encoding. Physical writes along the sweep
take two ticks per packet, so information is still local.
The XOR answer alternates and both input modes work with every
choice of downstream cells.

## What is preserved

At any generated level j, the shorter clock prefix determines the
first three control bits at every even tick. Together with the
literal enable it determines the fourth. Thus a fixed sequence
of reversible packet sweeps gives the exact transition from one
visit to the next. The clock prefix returns and the enable flips.

- The transition and its inverse act on the entire infinite word.
  Truncation at any packet boundary commutes with both. Equality
  through that boundary is preserved and reflected.
- Each finite prefix of m packets together with its enable returns
  after 2^(4m + 1) visits. This is an upper bound on its period.
  A desired prefix can also be arranged at any chosen visit by
  applying the inverse before loading. The recurrence theorem
  requires no such preparation.
- For 4k below the generated depth, the inlet remains 000E through
  k consecutive sweeps. The earlier sampled signal determines E up
  to the level's fixed polarity. If the first packet starts with
  two zeros at arrival, it counts modulo four, advancing by E at
  each sweep in this interval. The intervening clock activity may
  change the packet before the next arrival.

These results preserve information and describe arbitrarily long
controlled operations. They provide neither a branch driven by a
downstream result back at the inlet nor a universal instruction set.

## Verification

- [Inlet](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep.lean) and [cycle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepCycle.lean)
  give the all-time equations `steps` and `execute`.
- [Prefix](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepPrefix.lean), [load](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepLoad.lean)
  and [period](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepPeriod.lean) prove `prefixLaw`,
  `run`, `repeats` and `programmed`.
- [Trigger](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepTrigger.lean) and
  [board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepBoard.lean) prove `early`, `bursts`,
  `meter` and the physical XOR case `direct`.
- The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span_sweep.py) decodes all 64 packets at
  24 successive two-tick samples around five visits, on both
  choices of enable. It independently samples the reader and
  its answer. The [unit tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span_sweep.py)
  check short windows by direct Python evolution.
