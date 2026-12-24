# Returning the changed bit to the next comparison-controlled write

A station now runs repeatedly with **changing controls and changing
stored data on one orbit**. Its result controls a second write. At
the next recognized operation, that second destination holds the
value written last time. The station has the same literal operands
on every pass.

For mode X = 0 the two sampled bits count modulo four. For X = 1
the first stays high and the second toggles. A separate initial
cell sets the second bit in either mode. The construction allows
arbitrary further cells to the west.

## One transition

Measure depth d at physical site t − 26 − d on tick t. In the
following diagram t is any recognized tick.

```text
depth              8        15   16             20

t                  C         X    1
                                  │
t + 4                             R              W
                                  └──► toggle ───┤
t + 6                                            W XOR R
                                                 │
next hit + 4                      X OR NOT R     W XOR R
```

Except for initialization, C is literally the depth-seven
comparison from the preceding odd launch. It alternates high and
low. A four-tick operation gives R = 1 XOR (C AND NOT X).
The two ticks after that toggle W precisely when R is high.

Between writing and reading, the bit at depth 20 can change.
The return is exact at the next read. The intervening evolution
acts as the identity on that bit for either value, with arbitrary
data further west, once the eastern context is fixed.

## Which operations count

One pattern on 46 consecutive cells identifies the phase on the
moving eastern edge. Six other cells recognize when a packet is
ready. Neither check looks at C or W. Together they give exactly
the hits at ticks

```text
524288 n + 362
524288 n + 16746      for n = 0, 1, 2, ...
```

The timing follows from the pattern test. No action or change to
the rule occurs at detection. The detector is a clock for this
operation and says nothing about halting.

## Formal checks and replay

- [identified](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingClock.lean) and
  [schedule](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingFire.lean) prove both directions for all ticks.
- [actual and computes](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingGate.lean) connect an earlier
  comparison, the live packet and the next result.
- [toggle, toSecond and toFirst](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingWrite.lean) verify both
  return intervals. [step and netIdentity](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingMemory.lean)
  apply to every consecutive pair.
- [beginAt, increment, alternative and live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingCounter.lean)
  supply the finite initial patches and the indefinite transitions.

The check packs 32 pairs of epochs for each of two modes into
64 independent lanes. Lean checks the transitions inside the
kernel and proves they continue indefinitely. The independent
replay searches every tick through six hits in all four initial
settings. It also samples the preceding marker, comparison,
operands and writes with the ordinary orbit runner.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing
```

## Limits

The mode and recurring phase sequence are fixed. The stored bit
feeds its own next write. No control path from it back to the
earlier comparison is established. The two-bit recurrence alone
gives neither an unbounded counter nor access to the whole
western memory.
