# Four writes at one record receiver

[Priority](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriority.md)
has an old bit at a fixed header. The record array itself can perform
later reads, with no changes to the encoding. Each occupied slot
serves as a smaller receiver. All the results below hold on a single
autonomous Rule 30 orbit.

Use slots numbered from zero toward the west. Let slot k hold Z, followed
by A and B in the next two slots. The next occupied slot after B lies
d slots farther west and holds C. All other records and the entire
eastern suffix beyond the header are arbitrary. Observe physical position
`−8k−t` at tick t.

| Tick | Value at the same moving receiver |
| --- | --- |
| 1 | NOT Z |
| 5 | Z equals A |
| 9 | A equals B |
| 4d + 9 | C XOR F(A, B) |

The spacing selects F. Adjacent slots give NOR, one empty slot gives
AND and two or more empty slots give B. The last delay is unbounded
over the family. The four data bits and spacing are supplied literally.
No output or control sequence is loaded in advance.

## How the last write arrives

Put T = 4d. Just before T the marker of slot k + 2 is high and its
stored data is B. A receiver without a later record holds forever.
With C present the marker first drops at T and the data changes to C.
The next cell still carries NOT B. One Rule 30 update therefore computes
whether B equals C. Four ticks later this equality is present eight rays
farther east. Four more ticks take the message to the last write.

The table shows the actual three cells consumed by each final local
update. The first two columns count from time T and ray −8k. The triple
is ordered from west to east.

| Tick offset | Output ray offset | Inputs one tick earlier |
| --- | --- | --- |
| 1 | −16 | C, 0, NOT B |
| 5 | −8 | B XOR C, NOT B, 1 |
| 9 when d = 1 | 0 | A XOR B XOR C, NOT B, NAND(A, B) |
| 9 when d = 2 | 0 | ((NOT A) AND B) XOR C, B, (NOT A) AND B |
| 9 when d ≥ 3 | 0 | C, B, 0 |

## Verification and limits

- [Link](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLink.lean) and [Read](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkRead.lean) prove the
  approaching edge, first marker drop, idle behavior and comparison.
- [Template](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkTemplate.lean) proves that the reference
  prefix of 19 cells enters a four-tick cycle by tick 20. This reduces
  every positive gap to one of five cases. [Gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkGate.lean)
  checks the finite table in the kernel and proves that the required
  cone lies within this prefix for every gap.
- [Tape](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkTape.lean), [Relay](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkRelay.lean)
  and [Series](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkSeries.lean) apply these facts directly to
  Priority rows. Theorems `series` and `inputs` give the two views above.
- Run [the independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link`.
  It samples all 16 inputs at gaps 1 through 12 and at gap 8192.

This is a finite sequence of operations with an arbitrarily distant
last argument. The theorem does not establish how to refill a slot with
an arbitrary computed value for indefinite reuse. The original header
need not recognize a second event for these internal reads to occur.
