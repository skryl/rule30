# A sequence of full additions from one Rule 30 seed

Three independently encoded binary words supply one bit each per
record. On the same orbit, the two digits of each sum appear at
adjacent cells. One tick later the cells report whether the sum is
zero or one. [The Lean theorem](../../../Rule30/SuccinctBalanceThirdStream.lean)
holds for every nonnegative record index j. Each finite input word
is followed by zeros.

For the enabled input let

    t = 17711 + 32915 j
    x = −6448 − 11798 j

Read the low bit at x and the carry at x+1, both at tick t. The
following words are in order of increasing site.

| Sum | Sites x−2 through x+2 at t | Sites x−1 through x+1 at t+1 |
| --- | --- | --- |
| 0 | 10001 | 101 |
| 1 | 10101 | 010 |
| 2 | 11011 | 001 |
| 3 | 11111 | 000 |

The middle triple in the first column of words is carry, low bit,
carry. Rule 30 therefore gives a zero test at x−1, a test for one
at x, and the complemented low bit at x+1. The ticks and sites do
not depend on any table entry. A separate stationary word
`010111000011` at −480 through −469 first appears at tick 1025
when enabled and never appears when disabled. It reports start,
independently of the sums.

## Why the next addition works

[Changing two launch sites](CHARGE.md#adding-an-independent-carry-at-one-designated-record)
can supply a third bit to an addressed two-input adder, but can
disrupt its later signals. Here the third bit gets a full instruction
of its own. All three are accumulated as delays in the same charge
counter. [A passive 715-ray field](../../../Rule30/SuccinctBalanceThirdPad.lean)
adds 488 ticks and preserves that count. It extends the guaranteed
active trace at the next gate from 56 to 79 ticks. By tick 71 of
this trace [all four cases have different words](../../../Rule30/SuccinctBalanceThirdDigits.lean).

The next three instructions add the three complemented inputs.
The six instructions together contribute exactly three 29-tick
periods. The field and the six instructions take
488 + 6 × 5390 + 3 × 29 = 32915 ticks and cover 44713 moving
rays. [The next record](../../../Rule30/SuccinctBalanceThirdRun.lean)
thus starts 11798 physical sites farther west with a common phase.
This is an induction on the actual unmodified orbit. No cell is
reset by the observer.

## Inputs, costs and limits

The input code is one enable bit followed by three self-delimiting
[compact words](SUCCINCT.md). The record number and the number of
observations are absent from that code. A raw western cell i uses
only the triple at position ⌊(−i−2)/44713⌋ and a phase modulo
1296677. [The independence proof](../../../Rule30/SuccinctBalanceThirdBit.lean)
works even for distinct earlier and later entries. Each expanded
record occupies 44713 cells. For longest word length L, the literal
width is 1296677 ⌈L/29⌉ + 20, between fixed periods of 1296677
and 35 cells. Both the width and observation times may be
exponential in the input code length.

The three operands are supplied in advance. There is no
carry from one record to the next. After the last nonzero input
the additions continue with three zeros. The start signal is
physical. Reading the answer at record j still uses an external
choice of location and tick. This construction gives neither a
universal source simulation nor a stronger explicit lower bound.

## Reproduction

~~~sh
make orbit_fast
lake build Rule30.SuccinctBalanceThirdStream
python -m unittest tests.python.general.test_complexity_trio
~~~

[The runner](trio.py) provides individual cell queries and literal
expansion. With words 00001111, 00110011 and 01010101, the AVX-512
and AVX2 runners agree on all eight input triples and the first
all-zero record following them. The last update occurs at tick
281032. The tests also check individual input cells beyond index
2¹⁷⁷ without expanding the row.
