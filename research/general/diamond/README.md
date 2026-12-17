# A written digit controls the next borrow

Rule 30 subtracts one from a binary word of arbitrary length. Each
incoming digit is stored at one physical site. The new digit steers
a nonlinear update at a second address. That result controls the
borrow into the next digit. **Changing just the new digit or the
returned result can reverse every later write.**

The compact layout takes 288 ticks per digit. A second layout puts
every digit of the input on one row and its decremented value on
the very next row. Preparing those simultaneous observations requires
extremely large spacings and waits. Both layouts run autonomously on
the same two periodic backgrounds.

## Try it

```sh
python3 -m research diamond --word 101000
python3 -m research diamond --word 000000 --replace 2 0 0
python3 -m research diamond --word 000000 --post 2 0
python3 -m research diamond 01 11 10 00 --extra 2
```

The first test subtracts one from 40. The high outputs give
`100111`, or 39. In execution order the low-order digits come first.

| Stage | Tick | Borrow in | Old digit | New digit | Low rewrite | Borrow out |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 0 | 1 | 0 | 1 |
| 1 | 288 | 1 | 0 | 1 | 0 | 1 |
| 2 | 576 | 1 | 0 | 1 | 0 | 1 |
| 3 | 864 | 1 | 1 | 0 | 1 | 0 |
| 4 | 1152 | 0 | 0 | 0 | 0 | 0 |
| 5 | 1440 | 0 | 1 | 1 | 0 | 0 |

For `000000`, the ordinary answer is `111111` with final borrow one.
The next two tests change the computation once at stage 2. The first
forces the new digit to zero. This changes the low rewrite and cuts
off the borrow, producing `000011`. The second leaves the new digit
alone and instead changes the returned low value to zero. This gives
`000111`. Every later digit receives a different borrow in each test.

## Follow the three cells

At tick t, ray j names physical site j + t. Stage k starts at
tick 288k with reference ray j = −436k. Let A and B be the cells
on j − 89 and j − 1, respectively. The controller C starts at
j + 73. The initial row has one site per data bit, without copies.
A pair `ab` means that A starts at a and B starts at b. For a binary
input digit x use a = 0 and b = NOT x.

| Relative tick | Ray | Value |
| ---: | --- | --- |
| 0 | j + 73 | C |
| 0 | A, B | a, b |
| 47 | A, B | NOT a, NOT b |
| 47 | j, j + 1 | C, 0 |
| 48 | A, B | U = a, V = (NOT b) XOR C |
| 109 | A | W = U XOR (C AND NOT V) |
| 110 | A | Z = NOT W |
| 288 | j − 363 | next C = if C then ((NOT U) AND Z) else U |

The write to B at 48 is a single Rule 30 update of the triple
`(NOT b, C, 0)`. The low cell has been complemented at 48, then
is reused as the target of a Toffoli gate with one negative control.
When C is one and U is zero, **V becomes NOT V on A, then V again
on A, and finally the next C**. At the next instruction j decreases
by 436, so that its controller is exactly the result site j − 363.

This table also works if the two first writes are replaced by
arbitrary independent U, V at tick 48. Leave every other site
alone. At tick 110, one may further replace only Z by any value.
The same last line holds for that value, and the entire remaining
program survives. Both interventions are diagnostic comparisons.

## The arithmetic

With a = 0 the old digit x at tick 47 is replaced by x XOR C. The
new digit is V. The low rewrite W equals C AND x. The next borrow
is C AND V, using the new digit. A low rewrite of one therefore
marks exactly the first one in the word when subtracting one.
The first one consumes the borrow. With no such digit the borrow
continues indefinitely.

If D and E are the integers on n old and new digit sites in order of
increasing significance, the verified identity is

```text
E + incoming borrow = D + 2^n × outgoing borrow.
```

Thus initial controller zero is also allowed. The more general
instruction with a = 1 inverts the controller independently of b.

## The same rays are used again

A single change to a packet's data before the run changes only those
literal sites on the initial row. On reaching the packet, the entire
rows still differ only at the specified one or two sites. At the first
write tick this is true once again. Between those samples the two
configurations can differ on other cells.

Consequently a succession of diagnostic flips of A and B just after
their first writes gives the same entire row as placing those flips
at the corresponding sites on the initial row. This works jointly
through any finite list of instructions. At every subsequent return
of that prefix, the revised old data, nonlinear writes and decisions
are observed again, with no further changes.

In the unedited all-`01` program with controller one, every old high
digit is zero and every new high digit is one. Replace only Z by zero
in any one instruction. Now every later high address still sees zero
as its old value but writes zero instead. The theorem also observes
arbitrarily many of these changed writes on the same row in a single
comparison, at the times below.

## Simultaneous arithmetic

Insert `01` packets between the active pairs. These preserve either
value of C. Define the positions of the active packets by

```text
P(k) = 2^(512 + 436k)
s(0) = 0
s(i+1) = s(i) + P(s(i)).
```

Up to and including position s(n), the common observation time for
any m ≥ 0 is

```text
T = 288 × s(n) + m × P(s(n)).
```

At T + 47 the old digits occupy B at all these positions. At T + 48
the new digits occupy exactly the same rays. At T + 109 the markers
occupy the corresponding A rays. All three statements follow from
the period of a finite prefix in the right-moving frame. Earlier
instructions have already propagated the borrows before these
aligned samples. For n data bits the next controller can also be
read at the extra position s(n).

The compact layout has no inserted packets. Its Python replay
computes all ticks and verifies every remaining word after each
instruction. It does not attempt to simulate the simultaneous
spacing. Lean covers both schedules.

## Proofs

The entry import is [DiamondBatch](../../../Rule30/DiamondBatch.lean).
The namespace is `Rule30.Diamond`.

* [DiamondCore](../../../Rule30/DiamondCore.lean) gives the 436-bit packet,
  76-bit controller word and 288-tick update.
  [DiamondBounds](../../../Rule30/DiamondBounds.lean) checks that arbitrary
  right continuations cannot corrupt the relevant cells.
* [DiamondInput](../../../Rule30/DiamondInput.lean),
  [DiamondRewrite](../../../Rule30/DiamondRewrite.lean) and
  [DiamondAdvance](../../../Rule30/DiamondAdvance.lean) check the substitution
  table and the entire unread stream.
* [DiamondSeed](../../../Rule30/DiamondSeed.lean) and
  [DiamondOrbit](../../../Rule30/DiamondOrbit.lean) establish the raw input
  sites, fixed backgrounds and ongoing physical computation.
  [DiamondReload](../../../Rule30/DiamondReload.lean) and
  [DiamondBatch](../../../Rule30/DiamondBatch.lean) give the full-row
  comparison with changes to the initial data.
* [DiamondSignal](../../../Rule30/DiamondSignal.lean) proves uniqueness of
  the stop mark. [DiamondLink](../../../Rule30/DiamondLink.lean) proves
  propagation from an actual written bit.
* [DiamondReturn](../../../Rule30/DiamondReturn.lean) and
  [DiamondArray](../../../Rule30/DiamondArray.lean) align arbitrary finite
  prefixes. [DiamondSubtract](../../../Rule30/DiamondSubtract.lean) proves
  the arithmetic identity and the two consecutive physical rows.
* [DiamondBroadcast](../../../Rule30/DiamondBroadcast.lean) and
  [DiamondAfter](../../../Rule30/DiamondAfter.lean) check simultaneous changes
  after just one physical substitution at either of the two times.

The advancing control holds one bit. The returns repeat the same
arithmetic on a finite range. They do not feed the resulting word
back as the input of a new decrement. The stop mark is observed at
moving samples. A universal program and a stationary halt detector
remain open.
