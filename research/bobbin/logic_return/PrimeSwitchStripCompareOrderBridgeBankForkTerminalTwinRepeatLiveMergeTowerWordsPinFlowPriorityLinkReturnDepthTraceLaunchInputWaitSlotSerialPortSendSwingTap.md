# A stored comparison chooses whether to read farther

Place the [four-bit selector](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMux.md) at its read phase, with
four **literal input bits** W, K, B and C next to a fixed 58-cell header.
The rest of the western half-row can carry other data. On a finite
input the next launch always finds a marker. It reads the first
candidate exactly when the just-computed comparison succeeds.
Otherwise the read continues beyond it. One finite initial row
gives arbitrarily distant recurring reads and XOR writes.

## The controller and the read

Use the coordinates q(j) at physical site t − 26 − j on tick t.
The four inputs occupy q(20) through q(23). At t = 0, sites
−45 through 12 contain the bits of 0x3a6f09b21cbac73, low bit
first, with zeros farther east. This 58-cell word returns in the
moving frame exactly on multiples of Q = 524,288 ticks.

At each launch the machine forms C′ = C XOR NOT(if W then K else B).
The value on q(23) at tick 24,960 after launch is C′ and it is
there again at the next launch. The other cells then contain
W′ = NOT W, K′ = K XOR NOT W and B′ = B XOR K XOR W.

At the new launch look west from B′. Let d be the distance to the
nearest one, so the first candidate at d = 1 holds C′. Two rays
leave B′ and K′ moving west at one cell per tick. From relative
tick 1 compare them to B′ and B′ OR K′ respectively. Their first
departure occurs at τ = ceil(d/2). If the K′ ray differs then
d = 2τ − 1, otherwise d = 2τ. The first K′-ray test is exactly
C′. Thus d = 1 if and only if the **previous** C equaled the
operand chosen by W. The detection rule does not change any cells.

## The write at the selected position

Read U and X immediately behind the marker in that launch row.
Both invert on every tick up to τ. At τ + 1 the X path holds

- X XOR U when B′ is high, or when d is odd and K′ is high.
- X XOR the parity of τ + 1 otherwise.

There is also a fixed operation at q(25) after two ticks. It toggles
its old value exactly when B′ OR K′ is high and C′ equals q(24).

Start with B high, C low and a blank tail. On launches numbered
4 × 2^i × (2n + 1) from zero, the first marker has a fixed depth
dᵢ independent of n. The dᵢ increase strictly, beginning at 1.
B is high at all these launches, so the XOR rule applies each time.
For W = K = 0 a direct replay gives the following examples.

| Launch | d | U | X | X after τ + 1 |
|---:|---:|---:|---:|---:|
| 4 | 1 | 0 | 1 | 1 |
| 8 | 5 | 1 | 1 | 0 |
| 16 | 6 | 0 | 1 | 1 |
| 24 | 5 | 0 | 1 | 1 |

## Verification and limits

- [Machine](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapMachine.lean) proves the physical
  selector transfer in `wire`. [Clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapClock.lean)
  proves exact synchrony in `timing`.
- [Locate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLocate.lean) proves the first departure
  in `hit`. [Choose](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapChoose.lean) proves the
  address test in `chosen` for finite western data.
- [Rank](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapRank.lean) proves `increase` and
  [Visit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapVisit.lean) proves `visit` and `duration`.
  The first departure is at most one block of Q × 4 × 2^i ticks
  after its launch for these visits.
- [Write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapWrite.lean) proves the local result.
  [Control](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapControl.lean) proves `edgeGate`,
  `route` and `unbounded`.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap.py) checks the 16 literal inputs with one
  nonempty tail and 24 successive positive launches on the example.
  Run `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap` after
  building `orbit_fast`. The table is finite replay data.

The reader can identify a departure using two stored expectations.
The proof follows a separate pair of rays from each launch. It
does not supply one reusable head for all overlapping searches.
The four controller cells evolve independently of deeper cells.
The derived XOR operations alone give neither general addressing
nor a simulation invariant for a universal machine.
