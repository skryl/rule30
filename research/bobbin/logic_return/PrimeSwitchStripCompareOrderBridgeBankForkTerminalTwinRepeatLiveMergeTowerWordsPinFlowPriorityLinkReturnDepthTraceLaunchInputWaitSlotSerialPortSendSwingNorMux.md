# A changing selector chooses between two stored bits

A four-bit operation repeats on its own updated data. The bit W
chooses between two independent bits K and B. The chosen bit
determines whether a fourth independent bit C toggles.

```text
old registers               new registers

W ──────────────┐           W′ = NOT W
                │           K′ = K XOR NOT W
K ──► if W = 1 ─┤           B′ = B XOR K XOR W
                ├────► S
B ──► if W = 0 ─┘
                            C′ = C XOR NOT S
```

All four updated registers supply the next operation. An initial
patch of 62 cells suffices. The update of C depends nonlinearly
on the first three stored bits. For fixed W, changing only
the unselected bit leaves C′ unchanged. Changing only the selected
bit reverses C′.

## How the choice is made

Take the two hits of the [returning NOR station](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNor.md)
that begin with R low. The first gives a physical write

```text
T = C XOR (W OR B).
```

On the second hit, W is unchanged. K now holds K XOR NOT W.
The second physical write gives

```text
C′ = T XOR ((NOT W) OR (K XOR NOT W)).
```

When W is low, these two writes toggle C by NOT B. When W is
high they toggle C by NOT K. This is a selection between the
values. Both addresses participate in the fixed circuit.

The four data bits lie on depths 20 through 23, where depth d
means site t − 26 − d at tick t. The first simultaneous reading
is at tick 366. Each hit reads C four ticks after recognition
and emits the new C on the same ray 8,580 ticks after recognition.
That value returns for the next hit. The first selected write
is at tick 25,326 and the next four-bit operation starts reading
at tick 524,654.

## Proof and replay

[prepare and high](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxSetup.lean) supply independent inputs.
[write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxApply.lean) proves both write intervals for
every hit. [selected](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxSelect.lean) derives the selection
rule and [run](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxMachine.lean) gives the invariant for
arbitrarily many operations. These are kernel-checked Lean results.

After four operations the three selector inputs return and C
complements. [reset and complement](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxBlock.lean) also
prove this on the raw rays at tick 2,097,152, with arbitrary data
further west. The native replay checks all 16 inputs, both
intervening writes and returns in four operations, and that raw
prefix. The finite replay ends at tick 2,097,518.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor_mux
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor_mux
```

The operation is nonlinear but has finite state. W alternates
on a fixed schedule, and changing C cannot affect W, K or B
in this orientation. Arbitrary data past the four bits is
permitted. General access to it remains open.
