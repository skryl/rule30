# Four cells per packet and two ticks per write

A finite list of m four-bit packets occupies exactly 4m program
cells plus one inlet bit on a zero background. Every two ticks
a moving register consumes one packet. The **whole remaining
interval** then holds the encoding of the remaining packets.
The encoder never needs the inlet or any intermediate answers.

A new sweep starts every two ticks while the preceding sweeps
continue. It reads all four results of each previous write as
its next packet. This is a four-bit version of the
[two-bit word sweep](PrimeSwitchScan.md) with an explicit local
inverse for the unread suffix and a nonlinear gate at each step.

## The moving operation

Number eastbound rays by j at physical site t − 26 − j. The four
incoming bits are A, B, G, C. The packet just beyond them holds
U, X, Y, Z. Two ticks later its cells hold

```
A′ = U XOR ((A OR B) AND [G = C])
B′ = X XOR ((B OR G) AND [C = U])
G′ = Y XOR ((G OR C) AND [U = X])
C′ = Z XOR ((C OR U) AND [X = Y])
```

Those four cells form the incoming register for the next packet.
The last bit alone can hold, complement, set or clear its value.
Choosing U = Y = 0 implements Z XOR (C AND NOT X). Importantly,
the new register is also written to the current packet position
for the next sweep.

## How the remaining data survive

The [literal tape](PrimeSwitchMarkerTape.md) uses long gaps to
restore individual unread bits. Here a short code changes their
physical values. Let s be the raw unread bits in order from east
to west. After taking the first four bits, the next raw suffix r is

```
r[i] = s[i+4] XOR ((s[i] OR s[i+1]) AND [s[i+2] = s[i+3]])
```

This expression uses no register bit. Given a first packet and r,
append bits one by one using the same equation solved for s[i+4].
Each step uses only the preceding four bits. Repeating this
construction from the final packet back to the first gives the
initial encoding. At every split the unread suffix has precisely
the code that the same encoder gives it in isolation.

Each full sweep is reversible too. Recover the old packet from the
new packet and its preceding new packet, using the inlet at the
beginning. This preserves all logical data even as it changes
which packets a later sweep reads.

## One example

Put E on ray 3 with zeros farther east. With the first packet
(0, 0, Y, Z), the value NOT Y + 2Z holds when E is low and
increments modulo four when E is high. Each new value controls
the next packet in the sweep. The rest of the word is unrestricted.

## Verification and limits

- [Code](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeCode.lean) proves `inverse` and
  [Prefix](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipePrefix.lean) proves the exact length
  law. [Compile](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeCompile.lean) handles finite
  and infinite inputs.
- [Scan](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeScan.lean) proves `restAt` for every
  split. [Register](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeRegister.lean) proves
  `passage` and `retained` on the physical cells.
- [Sweep](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeSweep.lean) proves `whole`,
  `restore` and `firstSame`. [Meter](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeMeter.lean)
  proves the counter law. [Board](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeBoard.lean)
  proves `forever` and `simultaneous` on finite patches.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe.py) compares the register and the entire
  remaining code after every step. Tests cover all 256 two-packet
  inputs under both inlet choices. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe`
  for 32 sweeps of 64 packets using `orbit_fast`.

An arbitrary infinite logical input may require a nonperiodic
initial tail. The finite construction supplies the chosen prefix
only. The prefix law also rules out any influence from later
packets back to earlier addresses in this representation.
