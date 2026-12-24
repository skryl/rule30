# One computed answer can drive a second write and a third address

On the [four-register controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTap.md), a single read of
generated memory produces two physical results. They both affect
later accesses. The first result chooses a route. Along one route,
the XOR answer chooses a second address. Along the other, it drives
a second XOR with an independent target, and under a spacing
condition also selects a third address.

## Two adjacent outputs

Use the seed with B high, C low and an initially blank western tail.
At level i, let P = 2,097,152 × 2^i ticks. On odd multiples of P
the nearest occupied cell west of B has depth d = dᵢ. Write U, X
for the two cells beyond it and τ = ceil(d/2). At τ + 1 ticks after
the launch the paths of U and X carry two results, the command J and
the answer W = X XOR U. Here W denotes the write result, independent
of the name of the first controller register.

At P ticks after this launch all cells from depth 1 through d are
clear. The next two candidate marker cells now contain J and W up
to fixed polarities. The polarity of W can depend on J. It cannot
depend on X or any cell beyond X. No observer changes any value.

- If the first candidate is low, the earlier W chooses between
  depth d + 2 and a more distant location.
- If the first candidate is high, depth d + 1 is selected. The
  previous W is now the payload up to a fixed bit. It drives an
  XOR with the next target and becomes the next command, each
  with a fixed polarity.
- If dᵢ₊₁ = d + 1, that next command tests for depth d + 2 at
  **3P after the original launch**. Otherwise the depth d + 1
  marker repeats every 2P on this schedule.

In the second case the same computed bit is both data and control.
On intervening launches the system continues evolving. These
claims concern specified launches and do not exclude other reads.

## What is independently variable

Change just the three original cells at depths d + 1 through d + 3.
At any one odd multiple of P the same eight finite input rows give
all eight triples of J, W and the old target of the second XOR, each
once. No marker is inserted. A triple repeats on its own row after
eight visits at this level. This applies at unbounded depths. The
input producing a given triple can depend on the visit.

On the blank seed itself, the first command alternates between the
two choices exactly when dᵢ₊₁ = d + 1. A gap of two makes the
second test alternate. A proposed route to two successive varying
choices would require three consecutive depths. The [column
identity](../../../Rule30/CouplerStripeRiseLimitMask.lean) excludes
that spacing. For two successive complementing columns with even
half-periods P and 2P, their next western neighbor returns after 4P.
Thus the third depth cannot be the next new marker. The single
transfer and the eight input tests below use only one adjacent pair.

## Replay at level 1

Begin with the first two controller cells low and B high. Vary
only the initial cells at relative depths 6, 7 and 8. The native
replay measures launches at 4,194,304, 8,388,608 and 16,777,216
ticks. The first read selects depth 5 in all eight cases. If J is
zero, its W is the actual next command, with no polarity change.
V is the old target at depth 8 on the second launch.

| Three input cells | J | W | V | Second depth | Third depth |
|---|---:|---:|---:|---:|---:|
| 000 | 0 | 0 | 1 | 6 | 8 |
| 001 | 0 | 0 | 0 | 6 | 10 |
| 010 | 0 | 1 | 0 | 6 | 7 |
| 011 | 0 | 1 | 1 | 6 | 7 |
| 100 | 1 | 1 | 0 | 11 | 6 |
| 101 | 1 | 1 | 1 | 8 | 6 |
| 110 | 1 | 0 | 1 | 7 | 6 |
| 111 | 1 | 0 | 0 | 7 | 6 |

For example, changing only the middle input in 000 keeps depth 6
on the second launch and changes the third depth from 8 to 7.
The numbers in this table are finite replay data.

## Checks

- [Transfer](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineTransfer.lean) proves the two
  offsets in `compare` and `transfer`. [Choice](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineChoice.lean)
  proves the exact next address tests in `chosen`.
  [Time](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineTime.lean) proves `early`.
- [Relay](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineRelay.lean) proves `relay` for both
  the next XOR and next command. [Nested](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineNested.lean)
  proves `progression` and the obstruction `stuck`.
- [Pins](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLinePins.lean) proves uniqueness in `inputs`.
  [Repeat](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineRepeat.lean) proves `recurrent`.
  [Actions](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineActions.lean) combines both cases
  at unbounded levels in `arbitrary`.
- [Cadence](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineCadence.lean) and
  [Generated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGenerated.lean) classify the
  blank seed in `evenCommand`, `oddSecond` and `generated`.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line.py) checks the table. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line`
  after building `orbit_fast`.

The address tests progress west through the generated data.
No dependency returns to the earlier controller bits. There is
no general instruction decoder or invariant preserving a
universal computation.
