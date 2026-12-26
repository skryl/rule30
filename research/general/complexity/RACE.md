# A fixed first report from a table for the entire row

Watch sites −10985 through −10970, starting at tick zero. Stop at
the first occurrence of either word.

| Word | Decision | Site −10984 one tick later |
| --- | --- | --- |
| `0010100011111001` | accept | 1 |
| `1010100011111001` | reject | 0 |

There is no query time in this decision problem. Both words use the
same fifteen-site [bell](../../../Rule30/BobbinLogicTailPrimeRotorLive.lean).
The local rule itself updates the bell's first site to the decision bit.
The observer uses the **first** report. The theorem places no restriction
on later reports. An occurrence test for the accepting word at *any*
time would be a different problem.

## What is complete

A layered binary decision diagram has m+18 address digits, one initial
state, two explicitly tabulated transitions at each state of each layer
and a Boolean output for each terminal state. Every address starts at
the initial state. Set N = 2^m. Number the sites westwards from
anchor(N) by j = 0 through 2^(m+18)−1. The two exteriors are zero.
The table must print the entire template below, with free values at
the N command pins. Reject malformed tables, including those with
fewer than 18 layers. Alternatively promise template membership.

| Bit order within each address | Complexity of this first-report problem | Reductions |
| --- | --- | --- |
| Most significant first | P-complete | logspace many-one |
| Least significant first | PSPACE-complete | polynomial-time many-one |

These bounds measure the size of the diagram. They do not classify
first reports on unrestricted starts. In particular the physical width
and time here can be exponential. For the ordinary explicit prediction
problem the lower bound remains [NC¹-hardness](UNIFORM.md).

## Why one extra cell is enough

Let v be the N command bits in increasing address order. Use the
[finite receiver](../../../Rule30/BobbinLogicTailPrimeRotorProgram.lean)
with its original clock and a single high at address size(N),
immediately west of its original support. Its five-state calculation
starts at 2. Write b = 1 if the final label is 2, otherwise b = 0.

~~~text
pad     = 13(1+565N) mod 20
epochs  = (1+565N+3pad)/20
wall    = 36+9586N+756+56pad
anchor  = wall+25282
size    = wall+100345+168(4epochs+9)
T       = 65422+672epochs+168b
~~~

The original receiver first rings at T. The extra high travels at the
rightmost edge of a difference between two orbits. At T this edge is
at −11153 on the early outcome and −10985 on the late one. Therefore
the bell is unchanged through its first occurrence in either case.

The site next to the bell is low on the original orbit at T. To
[prove this](../../../Rule30/ComplexityBellEdge.lean), extend a known
period-14 supply by another block. Four residue cases in the rotor's
exact local evolution verify the low. The one extra site needed at
the edge of the initial cone is already zero in this extension. Thus
the new high flips the low exactly on late reports. The
[contact theorem](../../../Rule30/ComplexityBellContact.lean) also
allows a free literal z at the extra site. The delivered bit is z AND b.
The first two bits of the bell are 01, so the
[next physical update](../../../Rule30/ComplexityBellRace.lean)
takes its complement.

## Constructing and recognizing the template

1. Use the 36-bit starter and N consecutive width-9586 fields from
   the [binary printer](BINARY.md). Command i controls site
   j = 6591+9586i. Omit the final zero command of the timed problem.
2. Starting at j = 36+9586N the remaining tape is independent of the
   command bits. Its first 756+56pad+18844+4 cells come from one of
   twenty fixed closing words. This is at most 20,668 cells. A
   [period-14 tail](../../../Rule30/ComplexityBellSupply.lean) covers
   the rest through j = size−1.
3. Print one at size and zero beyond. The
   [whole-row theorem](../../../Rule30/ComplexityBellTable.lean) proves
   size < 2^(m+18) and identifies the physical initial row at every site.

For the table conversion maintain j modulo 67,102, a multiple of both
9586 and 14 larger than the closing word. Track five comparisons with
36, 9586N, 36+9586N, wall+18844+4 and size. Each comparison remembers
the first different bit in high-first order or the most recent one in
low-first order. Within the short closing word the difference of
residues modulo 67,102 gives the exact offset. For high-first input,
divide by 9586 as digits arrive and feed the last m quotient bits to
the command table. In low-first order skip the units digit and use
the next m digits with the [bounded carry](../../../Rule30/ComplexityBinaryDivision.lean)
starting at 3295. On pins this recovers the command address. At
constant cells the command value is irrelevant.

This adds a constant factor to table width and 18 layers. All threshold
bits are logspace computable. In particular pad depends only on N
modulo 20, obtained by repeated doubling. Division for epochs is by
a constant, so a transducer can scan the numerator from high to low
with a bounded remainder. Addition, shifts, multiplication by fixed
constants and repeated modular doubling also use logarithmic workspace.
A transducer can enumerate all product states, including unreachable
ones. It need not construct the expanded row.

For hardness take the [binary command reductions](BINARY.md) for
layered circuit value and quantified Boolean formulas. Both finish
at label 1 for true and 2 for false. The
[Lean theorems](../../../Rule30/ComplexityBellEnd.lean) give both
first reports and the next raw bit from the entire printed row.

For membership, a high-first raw table can be paired directly with
the residue and comparison states. Check the constant outputs at
every reachable leaf. Assign those leaves the identity map on five
labels and each pin its command map. Working from the leaves upward,
compose the effects for child 0 then child 1. This takes polynomial
time and gives the complete product on label 2. A low-first table
can instead be streamed in increasing address order with a counter,
checking every fixed bit and updating a single label at the pins in
polynomial space. Accept exactly when the final label differs from 2.
Neither algorithm requires access to an underlying command generator.
The complexity bounds and reductions use this argument and standard
source theorems. Lean checks the physical and algebraic identities.

## Checks

~~~sh
make orbit_fast
python -m unittest tests.python.general.test_complexity_race
lake build Rule30.ComplexityBellEnd
~~~

The [implementation](race.py) can materialize the entire table or
answer a single address. In both bit orders, four-command tables for
0000 and 0100 produced the same respective raw rows as the independently
installed receiver with the extra bit. AVX-512 and AVX2 each found
the first word at tick 142,702 for 0000 and the second at tick 142,870
for 0100. Site −10984 on the following tick gave 1 and 0 respectively.

For the separate [all-time alarm](BINARY.md#a-second-observation-using-a-fixed-physical-alarm)
the receiver uses a longer inverse guard. Its construction is available
from a command table. Finding a small whole-row table for that guard
or another all-time receiver remains open.
