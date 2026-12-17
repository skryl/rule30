# A cyclic tag test with alternating ties

Watch **0011 at sites −2 through 1 on every tick**. On the two-field
family below, this occurs exactly when the cyclic program with
appendants `0,100,∅` eventually reads a one at slot 2. No initial
one lies in that slot. There is no clock, intervention or external
reader in the alarm.

| Left and right levels | First marked generation | Carried cells | First 0011 |
|---|---:|---|---:|
| 0, 0 | 1 | 1 | 832 |
| 1, 1 | Never | 10 | Never |
| 2, 2 | 3 | 101 | 1404 |
| 3, 3 | Never | 1010 | Never |
| 1, 2 | 2 | 10 | 1118 |
| 2, 1 | Never | 10 | Never |

Take any n,m ≥ 0. A mark occurs iff **n < m or n = m is even**.
Its first generation is n+1, numbering the input zero. The first
physical report is at tick **832+286n**. Both the literal source
tapes and the finite physical patches require unboundedly many
states for a left-to-right scanner, even with correctness required
only on this family.

## The literal source family

As in [Trim](../../compass/trim/README.md), track each one by its slot, called
its color. Use substitutions S(0) = `1000`, S(1) = `0100` on colors.
Write colors in binary triples with E(0) = `100`, E(1) = `010`.
Define three sequences of color words.

~~~
A(0) = 00           A(n+1) = S(B(n))
B(0) = 01           B(n+1) = S(A(n))
C(0) = 111000       C(m+1) = S(C(m))
~~~

The binary input is **E(A(n)) 000 E(C(m))**. A generation processes
just the bits present when it begins. A color zero advances the rear
phase by one. A color one emits the rear phase and leaves it alone.
Each lifted block read from phase zero emits its original color and
restores zero. Consequently every joint lowering exchanges A and B
and decreases the levels by one.

If the left level reaches zero first, A(0) leaves rear phase two
and B(0) leaves phase one. The lifted right side contains both
colors after lowering, so either shift produces a two. If both
finish together, A(0) makes the three ones of C(0) emit twos.
B(0) instead yields rear phase one with four ones, a fixed nonempty
color state. If the right field finishes first, it emits three
zeros which delete without a net shift, leaving the left side safe.

## The physical state

The same [Shutter](../shutter/README.md) parser counts triples
before the first aligned `000` and groups the remaining triples
in threes. Those counts are 2·4ⁿ and 2·4ᵐ. The two integer logarithms
give the separate levels. The compiler never evaluates their parity,
compares them, or simulates the source. It uses [Toggle](../toggle/README.md)
with distances j = n and k = m and **the same fixed launcher**
`1010` on every tape. The auxiliary launcher is only a source of
the initial wave. The cyclic tag system being tested here is Trim.

At tick 816+286i, for every i from 0 to min(n,m), the lower field
is the western command with 286(m−i) ticks left. The eastern packet
starts at 8+143(n−i). Its cell four sites higher is one for A and
zero for B. During each joint generation the packet crosses eleven
thirteen-site intervals, changing state at every crossing. Its tag
thus changes once overall. Both distances and the current source
state agree at every joint generation in one uninterrupted orbit.

At a tie the two modes deliver exactly the same pulse at sites
4 through 11. Cell 12 decides the outcome and cell 13 is high.
Flipping only site 12 in a separate diagnostic reverses the result
in either direction. The unedited orbit needs no such operation.

This is a generation-level simulation on a structured family. It
compresses its promised inputs to two independent levels. In
particular the parser ignores the detailed colors and would alias
other tapes of the same field widths. It does not resolve arbitrary
cyclic tag halting or Rule 30 universality.

## Verification

[Alternating](../../../Rule30/ForwardLoomAlternating.lean) proves the two active
states, the source update and the safe trailing case.
[Source](../../../Rule30/ForwardLoomAlternatingSource.lean) proves the marked
generations and the field parser. [Code](../../../Rule30/ForwardLoomAlternatingCode.lean)
gives one finite encoder and both scanner lower bounds.
[Run](../../../Rule30/ForwardLoomAlternatingRun.lean) proves the initial launch,
physical lowering and exact alignment of every joint generation.
[Result](../../../Rule30/ForwardLoomAlternatingResult.lean) ties the one-cell
test to the literal source family and proves the odd recurrence.

~~~sh
lake build Rule30.ForwardLoomAlternatingResult
make orbit_fast
python3 -m research forward_loom_alternating 2 2
python3 -m unittest discover -s tests -p test_forward_loom_alternating.py
~~~

The [replay](forward_loom_alternating.py) runs the binary cyclic
program separately and samples the physical detector and tag cells
over a finite cone. The Lean statements have no observation horizon.
