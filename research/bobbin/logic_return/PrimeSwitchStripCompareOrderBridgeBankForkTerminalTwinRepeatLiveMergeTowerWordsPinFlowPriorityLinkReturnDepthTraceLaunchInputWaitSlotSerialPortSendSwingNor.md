# A changed bit becomes the control for a later write

The [returning station](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwing.md)
has a mode in which three independent data bits return together.
Call them W, K and B. During one visit a NOR involving W toggles K.
The next visit uses that **new K** to decide whether B changes.

No values need to be reset between visits. The three data bits
can start in any of their eight combinations. The cells further
west are unrestricted.

## One visit

Let t be a hit of the same moving pattern as before. The depths
20, 21 and 22 are physical rays. For example, depth 21 at tick s
is the cell at s − 47. R is the preceding gate result in mode zero.

| Time | Depth 16 | Depth 19 | Depth 20 | Depth 21 | Depth 22 |
|---|---|---|---|---|---|
| t + 4 | R | | W | K | B |
| t + 2,244 | | NOT R | W′ | K′ | B |
| t + 6,556 | R | | W′ | K′ | B′ |
| Next hit + 4 | NOT R | | W′ | K′ | B′ |

```text
W′ = W XOR R
K′ = K XOR NOR(R, W)
B′ = B XOR NOR(NOT R, K′)
```

The table lists simultaneous readings on one orbit. A blank
entry makes no claim. The formulas give the net operation over
the indicated intervals. An intermediate bit can change and
return before a reading.

## Where a changed value matters

Take two consecutive visits beginning with R low. On the first,
W is unchanged and K becomes K XOR NOT W. B is unchanged. On
the second, K retains this new value and B toggles exactly when
this returned K is low. Both original control inputs can affect B.

Across the pair the net action simplifies to

```text
W ← NOT W
K ← K XOR NOT W
B ← B XOR K XOR W
```

All right-hand sides here use the values **before** the pair.
This map is affine over the bits. The first three sampled bits
also give a modulo-eight counter if the high bit is decoded as
K XOR NOR(R, W). The timing and mode remain fixed. The result
provides reuse of changing records within a finite controller.
It does not establish unrestricted branching or unbounded
memory access.

## Checks

- [beginAt](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorSetup.lean) constructs a finite seed with
  any prescribed initial W, K and B.
- [transition](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorRun.lean) proves the entire table for
  every pair of consecutive hits. The proof uses 128 independent
  lanes with transitions checked by the Lean kernel.
- [readback](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorCarry.lean) connects consecutive writes
  through the returned K. [run and transmitted](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorSequence.lean)
  prove indefinite iteration and the effect of both initial controls.

The independent replay checks all eight initial triples for six
visits, comparing the sampled rays at all three offsets with the
claimed values. Its finite observation runs through tick 1,071,878.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor
```
