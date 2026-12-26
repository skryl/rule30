# Regenerating the finite state across arithmetic calls

The five-appendant source now supports an arbitrary finite control
table together with a live unary operand. **After every transition
both the new state and the new operand are in their original formats.**
The remaining selectors are identical for all runs of the same
length, even if the chosen rows differ at every call. A finite supply
of these selectors still has to be installed.

Write q for the h-bit state and let the operand be `5x + r`, with
r equal to 3 or 1. A row chosen jointly by q and r determines the
next h-bit state, an offset z, and nonnegative integer exponents.

~~~text
(q, 5x + r)  →  (next(q,r), 2^a 3^b 5^c x + z)
~~~

All entries can differ by state and digit. The caller never supplies
an execution trace. The trace in the Lean statement witnesses that
the arithmetic followed supported residues.

## Two parts of a transition

The register for an operand N consists of `5N + 3` copies of
`0013223` at rear cursor zero. Each high label occupies a five-bit
slot in the binary input. A pair of words called the
[guard](../../../Rule30/BobbinLogicTailTrioGuard.lean) surrounds
the remaining stock. It encodes q and is independent of N, of the
future stock and of the choice of table.

1. In `100(h+1)` sweeps the initial low 3 is removed, leaving N
   copies of the unit. The guard delivers one common initial pulse
   and h live state bits to two copies of a row selector around the
   remaining stock. Both selectors choose the row for q. The old
   guard and those selectors disappear.
2. The [selected operation](../../../Rule30/BobbinLogicTailTrioTransition.lean)
   reads the low digit of N and writes a new guard on the two sides
   of the stock. To restore the register convention it multiplies
   the requested scale by five and uses offset `5z+3`. This produces
   exactly `5N′+3` units for the chosen new operand N′.

Choose one k for the table so that every row satisfies
`23a + 39b + 37c ≤ 209 + 2300k`. The second part uses
`100(3+23k)` sweeps. Thus every whole transition takes the same
`100(h+4+23k)` sweeps. A sweep consumes exactly the binary queue
present at its beginning, so the number of individual commands can
still vary.

## A common remaining program

The [countdown proof](../../../Rule30/BobbinLogicTailTrioCountdown.lean)
strengthens delayed delivery. After each hundred-sweep slot, either
live pulse leaves the very same intermediate word. This holds at
all slots of an unfinished timer. The [supply proof](../../../Rule30/BobbinLogicTailTrioSupply.lean)
uses this property to build a balanced schedule of copies of one
selector. Each copy is used for an actual lookup. It contains all rows.

For each budget M and each n ≤ M, the theorem
[everyPrefix](../../../Rule30/BobbinLogicTailTrioController.lean)
provides a single pair of remaining words before quantifying over
the initial state, operand, trace or carried binary field. These words
suffice for the remaining M − n steps. The same installed queue works
at every such date.

For a fixed table and initial state, the explicit input for M steps,
operand N and an auxiliary word of m high labels has length at most

~~~text
35(5N+3) + C + 5m + D(M+1)^3
~~~

The constants can be large. The bound concerns unshared input length.
It gives no comparable bound on intermediate populations or command
time. A finite binary word stored in the radix-five numeral for N can
require exponentially many initial units in the word length.

## Using the generated state

The [last guard](../../../Rule30/BobbinLogicTailTrioReader.lean)
can select an arbitrary continuation for the computed state. It
also removes the extra low 3, returning the live operand unchanged.
For example, choose scale one and offset zero in every row. This
reads a word of digits 3 and 1 from low to high through any given
finite binary transition table. The higher digits, if present, remain
available for the selected continuation. With higher part zero,
the queue can exhaust exactly on acceptance.

A separate [output loop](../../../Rule30/BobbinLogicTailTrioPopulation.lean)
uses the generated state and remaining low digit to select any
nonnegative integer pair A, Z. For remaining operand `5y + i`, with
i in 1, 3, 4, it starts `Ay + Z` markers by a
[three-way affine operation](CyclerTwinProductDigit.md).
After t rounds of three sweeps each, every marker has become t
labels 1 followed by a fresh 2. From this one installation there
are exactly `(t+1)(Ay+Z)` highs at every such date. The queue drains
if and only if the marker count is zero.

The output loop has no chosen time limit. Its growth is linear and
it makes no further decisions. Restoring the program selectors
indefinitely remains open, as does realizing this source machine on
one unmodified Rule 30 orbit.

~~~sh
lake build Rule30.BobbinLogicTailTrioPopulation
~~~
