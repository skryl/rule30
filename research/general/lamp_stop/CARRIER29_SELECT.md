# A table result becomes the next address

A count H selects one of three literal bits. The cases are H = 0, H = 1, and H ≥ 2. The selected bit is encoded as the new count, so a second table can use it as an address on the same Rule 30 orbit. Any number of tables work, all with the same width and duration.

This operation consumes the old count. The larger [stationary indexed display](CARRIER29_INDEX.md) preserves it. Its output is a real marker delay at the input to the next operation. A chain of tables alone uses only the first two entries after its first stage. Fresh [counter commands](CARRIER29_REARM.md) can raise H again before a later lookup.

## Two new instructions

Both instructions accept the same period-29 carrier and a first 2121 marker arriving after 29H ticks. A common 129-ray entrance, 87 ticks long, distinguishes the three possible input histories. The open-input checks need at most the first 58 trits. The old marker may still be arbitrarily far away when the operation finishes.

| Instruction | Input zero | Input one | Input ≥ 2 | Width | Nominal ticks |
|---|---:|---:|---:|---:|---:|
| E, exact one | 0 | 1 | 0 | 927 | 688 |
| S, exchange | 0 | 2 | 1 | 997 | 717 |

For example, S followed by S gives the saturated count `min(H, 2)`. Each command leaves an arbitrary programmed continuation after its nominal time. All subsequent instructions see the new delay as a standard count.

## A complete lookup in four operations

The three bits in each program are the desired results for zero, one and many, in that order. The commands 0 and 1 add the named literal. Every table uses one add, two exact-one tests and one exchange.

| Table | Commands | Table | Commands |
|---|---|---|---|
| 000 | 0ESE | 100 | S1EE |
| 001 | 0SEE | 101 | ES1E |
| 010 | E1SE | 110 | SE1E |
| 011 | 1SEE | 111 | ESE1 |

Consider 101. The first E asks whether H is one. S then changes a positive answer to two. Adding one gives three on that branch and one on both other branches. The final E therefore emits zero exactly for the original address one.

Each table takes 2,581 nominal ticks and 3,566 rays. For m input literals, the first nominal tick is `6 + 488m` at entrance ray `2 + 715m`. After j complete tables, add `2581j` to that tick and `3566j` to that ray. At this date t and ray n, the **raw bit at physical site t + 1 − n is the complement of the selected bit**. That is the leading marker test. The following command responds to the full signal, independently of any observations.

## Replay

```sh
python -m research.general.lamp_stop.carrier29_select 101 101 010 100 111 001
python -m unittest tests.python.general.test_lamp_stop_carrier29_select
```

The initial input has two ones. The five tables produce new counts 1, 1, 0, 1 and 0, with raw samples 00101. The AVX runner receives only the physical row and a length-based list of windows.

## Scope and verification

The initial row has a finite patch, blank west and period 35 east. The installer compiles the local three-bit tables and rewinds their common timing prefixes. It uses the input length and the program. No intermediate address, table answer or input count is used to prepare the western patch. A separate raw memory cell for each table entry is not claimed. Edits to the table program may change many initial cells.

This implements finite cascades with a three-way address test. Wider live addressing and recycling fresh results through a persistent program remain open. The checkpoints move and are externally scheduled.

* [Shared entrance](../../../Rule30/LampStopCarrier29Select.lean), [exact-one certificate](../../../Rule30/LampStopCarrier29SelectTest.lean), [exchange certificate](../../../Rule30/LampStopCarrier29SelectSwap.lean)
* [Composition, installation and exteriors](../../../Rule30/LampStopCarrier29SelectWord.lean), [physical command laws](../../../Rule30/LampStopCarrier29SelectRun.lean)
* [Table correctness and second lookup](../../../Rule30/LampStopCarrier29SelectTable.lean), [all checkpoints in one run](../../../Rule30/LampStopCarrier29SelectCascade.lean)

## Does the first result control the second address?

Insert one pass-through add-zero between the two tables. Its generated nonzero flag at age 156 equals the first table's output. If the flag is low, flip that single site high. The second table now reads its one entry instead of its zero entry. The initial program, all remaining commands and their nominal times are the same in both branches.

```sh
python -m research.general.lamp_stop.carrier29_rearm 1011 E1SE0S1EE --raise-at 4
```

Here the first table is 010 and the second is 100. Three initial ones select the many entry, so the passed-through address is zero. The second lookup normally returns one. With the one-site change it returns zero. The [causality proof](../../../Rule30/LampStopCarrier29SelectEdit.lean) tracks both outputs through an arbitrary further program on a finite board. Neither ordinary computation needs an intervention.
