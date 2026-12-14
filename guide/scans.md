# VI. Scans and transformations

[Reading guide](../README.md#reading-guide) · [Paper, p. 101](https://rule30.computer/rule30-computer.pdf#page=101) · [Interactive circuits](https://rule30.computer/#circuits)

## How a scan uses the previous answer

A [fixed receiver](../TRANSIT_WEST.md) waits through an arbitrarily
long aligned delay. A [moving probe](../COMPASS_PROBE.md) recovers a
temporary write and uses it to change another address. A third layout
[links infinitely many controlled flips](../TRANSIT_LINK.md). It can
receive any finite string. For each fixed launch and finite seed the
incoming bits eventually stay zero.

A [programmable scan](../RING_SCAN.md) visits a finite vector of bits
in order. Its running state becomes an operand for the next update. A
sequence of these scans can add numbers of any chosen width. The compiler
chooses the number of scans and when to read the result.

In the [gate relay](../TWIN_RELAY.md) each gate writes both its answer
and its complement. One of those cells supplies an input to the next gate.
The other input comes from a packet. To program a computation with growing
memory, the running circuit would also need to choose and fetch new
operands.

**Why multiple passes?** On the [diagonal tape](../DIAGONAL_BLOCKS.md),
the last two new digits determine the old digit under the second.
This local inverse limits how far a carry can change the old word
without leaving a visible trace. Incrementing five ones followed by
six zeros, low bit first, takes at least 13 passes in any fixed
three-digit code.

## Which operations can a program supply?

**[Different programs in different records](../QUICK_LIBRARY_TRAIN.md).**
Each record can run its own gate on two stored bits every 15 ticks.
Successive results pass one stationary cell. The operands stay the
same from one round to the next.

[Run a four-bit program](https://rule30.computer/#circuits?demo=growth&mode=fourkey&t=512).
The key `4111` visits all 16 inputs in turn. Key `0000` preserves the
input. Every 512 ticks the two spacers and all 48 program cells return
on their moving paths. The [compiler](../COMPASS_FOUR.md) covers all
32,768 reversible operations in this layout, with a fixed dependency
order on the four bits.

Why leave two gaps? The [spacing proof](../TRANSIT_FACTORS.md) shows
that a six-site span is necessary to cover all these operations with
one common duration. On four consecutive cells, a smaller
[4,096-operation library](../TRANSIT_RETURN.md) has a sharp worst-case
duration of 64 ticks.

**[8,192 actions on four cells](../ACTIONS.md).** One fixed 26-bit program
visits every map that freely supplied boundary signals can induce on a
four-cell strip. All 16 inputs use the same schedule. The observer chooses
which ticks to sample. An independent replay checks 1,048,576 input and
time combinations.

The [classification theorem](../TRANSIT_ACTIONS.md) tests whether a
sequence of freely chosen boundary signals can produce a given table of
outputs. The [physical coverage test](../TRANSIT_ENTROPY.md) asks how
many such operations one evolving exterior can supply. The [space
bound](../TRANSIT_COST.md) and [period test](../TRANSIT_MULTIPLE.md)
give necessary conditions for full coverage.

Three questions distinguish these claims. Who supplies the boundary
bits? Who chooses the sampling time? After one operation, which data
are available to the next?

For example, [all eight gate inputs](../TRANSIT_FRONT.md) occur at
unboundedly many addresses on every nonempty finite seed with blank
tails. They recur alongside any chosen values on a finite set of higher
storage paths. An observer still chooses when to take that sample.

An [instruction sequence](../TRANSIT_INSTRUCTION.md) can prescribe
whether to use a second operand at each of several different receivers.
The other parts of the operations remain uncontrolled. A related
[five-tick register](../TRANSIT_LAG.md) gives a way to recover any
Boolean predicate by combining observations of one selector. The
observer performs that final XOR.

A [programmable receiver](../TRANSIT_SENSE.md) gives a single physical
bit sensitive to every low digit of a register of any chosen width.
Each pair can act as the inputs of an AND, up to polarity, by setting
the other digits appropriately. The program stays fixed. Its
preparation can change cells between the data digits.

---

Next · [VII. Paths to universality](universality.md)
