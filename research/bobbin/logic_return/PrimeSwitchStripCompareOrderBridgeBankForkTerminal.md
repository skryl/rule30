# Two computed bits select three physical register addresses

A common finite patch has four literal input cells A, B, C, D.
The first gate computes NOR at tick 3. The second computes AND
at tick 8. Their outputs select which ray is the first to keep
complementing after a shift of 16 ticks. The selected address
also performs recurring writes.

| First gate | Second gate | First active ray for 16 ticks |
| --- | --- | ---: |
| A OR B is true | Either | 527724 |
| Both A and B are zero | C AND D is false | 634886 |
| Both A and B are zero | C AND D is true | 645655 |

These are **different physical addresses**. If the short branch
is selected, every initial cell beyond the first outlet can vary
arbitrarily, including the entire second gate. Otherwise every
cell beyond the second outlet can vary. The four finite input
locations are 482607, 482606, 603581 and 603578. All remaining
cells are common across the 16 preparations, with zeros outside
the interval 0 through 603583.

A ray j is the physical site j − t at tick t. Both gates form in
parallel in the sense that neither needs data from the other to
compute its local result. The first decides whether the second
output is relevant to locating the register. There is no moving
probe, boundary input or edit during execution.

## Repeated physical writes

Let U be the first output at ray 482609 at tick 3. Let V be the
second output at ray 603583 at tick 8. Use any nonnegative r
and put T = 16 × (45115 + r). Each row below gives the input
tick of a one-step physical write.

| Tick | Ray | Condition | New bit |
| --- | ---: | --- | --- |
| T + 1 | 527724 | Always | old XOR (NOT U) |
| T + 3 | 527724 | Always | old AND (NOT U) |
| T + 4 | 634886 | U = 1 | (NOT old) AND (NOT V) |
| T + 5 | 645655 | U = V = 1 | NOT old |

At T + 3 both control cells of the first address literally read U.
At T + 4 on the enabled branch, the control cells of the middle
address are 1 and V. A one in the second control cell forces the
new middle bit to zero. A zero complements the actual old bit.
The same physical controls recur every 16 ticks.

## Why the proof is short enough

A guard is a ray that stays zero. At the next ray the update is
XOR with the bit just before that guard. If that bit is high
an even number of times per period, either initial phase returns.
The chosen phase changes which guard occurs later. With odd
parity the following ray complements every period.

The search proposes three strips of time-periodic columns.
The Lean kernel checks each proposal using ordinary packed
Rule 30 evolution, verifying the lower-prefix return, the terminal
flip, and a coverage mask. Coverage means every intervening column
has at least one high cell per period. Whenever a column is high,
the next column is overwritten independently of its own old bit.
Induction therefore extends agreement with the proposed strip by
at least one column every 16 ticks. This is why the same result
holds even when the unused initial suffix is completely arbitrary.

The short and long branches can have different future dynamics
outside the proved region. The result requires a prepared network
of finite size. Reusing such address decisions on an unbounded
writable store remains open.

## Lean and replay

* [Induction through a strip](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminal.lean#L39) and [packed checks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCertificate.lean#L42)
* [Three kernel-checked proposals](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalStrips.lean#L12)
* [Physical outlet selection](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalSwitch.lean#L65)
* [Literal gates and addresses](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalPins.lean#L44)
* [All later write times](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTiming.lean#L24) and [command equations](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalWrites.lean#L40)
* [Fixed exterior and suffix independence](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalExtension.lean#L21)

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal.py) constructs the initial patches
independently by scalar column recurrence. It checks all 16 full
orbits through their first active ray, with a prefix return at
tick 90880 to replay the proved 16-tick calendar earlier. The
unit tests also check the two short gate cones with scalar Rule 30.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal
```

## Earlier numerical branch

An [independent experiment](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_early.py) starts from the
finite prefix through 87867 of the 0x2473 orbit at tick 176768.
Its passive guards are 53207 and 58286. Flipping just the initial
pin at 53208 selects 183184. Flipping just the initial pin at
58287 selects 229338. These changes are in the preparation.

Instead, toggle the four initially high cells 53205, 53202, 58285
and 58284 by A, B, C and D. The native runs give 183184 when
A OR B, otherwise 229338 when C AND D and 87867 in the remaining
cases. This separate table is numerical evidence. The kernel
theorems above concern the three larger addresses.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_early
```
