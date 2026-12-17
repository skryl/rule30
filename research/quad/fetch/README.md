# A signed result selects a four-bit record at a fixed readout

A program of $n$ [Tally](../tally/README.md) instructions shares one
Rule 30 row with $n+1$ independent four-bit records. Write $S$ for
the program sum. An increment contributes $1$, a decrement $-1$,
`tAB` contributes zero and `sAB` contributes $\operatorname{NOR}(A,B)$.

* If $S>0$, the [Threshold](../threshold/README.md) pattern never occurs
  at site **−54**.
* If $S\le 0$, its first occurrence selects record $d=-S$.
  Rule 30 computes the NOR of the record's first two bits, uses
  that result to complement one of its last two bits and reads
  the changed pair. The answer is at site **−1561** exactly 4,946
  ticks after the start of the pattern.

For a Boolean lookup table $v$, program record $e$ as
$(\neg v_e,0,1,1)$. Then a fixed finite receiver accepts precisely
when $S\le 0$ and $v_{-S}=1$. For example, keeping both records
`0011 0111` unchanged, `dec` picks record 1 and returns zero.
`t00` picks record 0 and returns one.

## What the receiver does

Start with 13 ones in a shift register. Shift in the value at
site −54 starting at tick zero. On the first match of
`0010111100010`, ignore the next 4,933 ticks. Read site −1561
at the following tick and retain that answer forever.

This uses 8,192 possible registers, 4,934 delay states and two
answer states. The [transition](../../../Rule30/Quad/GliderFetchSensor.lean)
accepts only the two column bits and the previous finite state.
It receives no length, address, clock or signal to start watching.
Only one site is needed at any tick. There are 4,934 ticks to move
1,507 sites to the left after the match if one uses a mobile reader.
The receiver is external. The first pattern alone reports the sign
condition on the sum. The Boolean answer requires the delayed read.

## The selected record in ordinary cells

Let $t$ be the first start of the pattern and let the selected
record be $(A,B,C,D)$. Set $q=\operatorname{NOR}(A,B)$.
The [visit theorem](../../../Rule30/Quad/GliderFetchRead.lean) gives these
literal cells on the autonomous orbit, in the indicated order.

| Tick | Sites | Contents |
| --- | --- | --- |
| $t$ | −1457, −1458 | $A,B$ |
| $t+1035$ | −422, −423 | $A,\neg B$ |
| $t+1102$ | −388 | $q$ |
| $t+3864$ | −2641, −2642 | $C,D$ |
| $t+3866$ | −1263 | $\neg q$ |
| $t+4945$ | −1560, −1561 | $C\oplus\neg q, D\oplus q$ |
| $t+4946$ | −1561 | $C\land (D\oplus\neg q)$ |

The first write changes $B$. The NOR selects a write to $C$ if
$q=0$ and to $D$ if $q=1$. The last row gives the next tick after
this second write. For every $e<d$, the same table holds for record
$e$ with $177744(d-e)$ ticks added to every time and $54464(d-e)$
subtracted from every site.

A separate [diagnostic](../../../Rule30/Quad/GliderFetchResume.lean) tests the
causal role of the first write. Suppose $A=0,B=1$. At $t+1035$ restore
only site −423 from zero to one. The NOR result changes from zero to
one, the second write switches from $C$ to $D$, and the answer changes
from $C\land\neg D$ to $C\land D$. Every subsequent record still
presents its own data. Its visit shifts by 46 ticks and 46 sites to
the right. The ordinary construction uses no intervention.

## How the data stay independent

Let $L=1241n+646$. Each query instruction supplies 1,184 copies
of itself. Then come 594 decrements and $11n+6$ idle `t10`
instructions. The rest of the program consists of one 46-instruction
page per record, in descending address order. A page has 23 idle
instructions, these five instructions and another 18 idle ones.

```text
sAB   tCD   s(!A)B   s(!B)0   dec
```

The three `s` instructions add $q$, $A\land\neg B$ and $B$.
Exactly one contributes a unit, so the decrement balances each
page for all sixteen inputs. No table choice changes the arrival
at any later page. The [encoder](../../../Rule30/Quad/GliderFetchCode.lean)
uses literal input bits and their complements.

The physical record pages are disjoint. Put $E=14-3864L$. Record
$e$ occupies $[E+232208e,E+232208(e+1))$. Changing that record can
affect only cells in this interval. Its four bits occur literally
at displacements $-1379,-1380,-6427,-6428$ from the ray
$j_e=14+1184L-5048(L-46e-23)$. The entire region at or above
$E+232208(n+1)$ depends only on the query. All cells below that cut
depend only on the table and the common length. Both exteriors are
fixed, with period 816 on the left and all zeros on the right.

At the first active instruction in each page the running count is
$1184S-594$. For $S=-d$ the marker reaches physical site −78 at
record $d$. The preceding idle instructions place the first pattern
at −54 starting at

$$
t=3864L-116196-232208d.
$$

For $S>0$ the final count is at least 590 and the Threshold silence
theorem applies forever.

## Predicting the readout from the initial patch

Take queries of length $n$ consisting of $i$ decrements followed by
$n-i$ copies of `t00`. The [raw patch proof](../../../Rule30/Quad/GliderFetchWord.lean)
splits each finite initial bit string, read in ascending site order,
into a table part independent of $i$ and a query part independent of
$v$. This gives two lower bounds for a deterministic one-pass machine
predicting acceptance, even if it knows $n$ in advance.

* **Table first** requires at least $2^{n+1}$ states. Two distinct
  tables differ at some address $i$, and the very same query suffix
  must distinguish them.
* **Query first** requires at least $n+1$ states. Any two addresses
  are distinguished by a table that has a one at just one of them.

These are bounds for reading the initial bits. The temporal receiver
has access to the evolving Rule 30 cells. Its state count is fixed
for all lengths.

## Replay

```sh
make orbit_fast preload_fast
python3 -m unittest discover -s tests -p test_quad_fetch.py
python3 -m research quad_fetch dec --memory 0011 0111
python3 -m research quad_fetch t00 --memory 0011 0111
python3 -m research quad_fetch inc --memory 0011 0111
python3 -m research quad_fetch dec --memory 0011 0111 --flip
lake build Rule30.Quad.GliderFetchWord Rule30.Quad.GliderFetchResume
```

The [native replays](quad_fetch.py) check both stationary columns
at every tick from zero through 7,291,402, plus the record visits.
The tests include all 16 local record choices and all four eligible
local diagnostics.

| Input | First start | Read tick | Answer |
| --- | ---: | ---: | ---: |
| `dec` | 6,942,964 | 6,947,910 | 0 |
| `t00` | 7,175,172 | 7,180,118 | 1 |
| `inc` | None | — | — |
| `dec` with diagnostic | 6,942,964 | 6,947,910 | 1 |

The finite replays check concrete orbits. [Lean](../../../Rule30/Quad/GliderFetchOrbit.lean)
proves selection and infinite silence for the respective branches
at all input lengths. [Physical independence](../../../Rule30/Quad/GliderFetchSplit.lean)
and [literal placement](../../../Rule30/Quad/GliderFetchLayout.lean) hold on
those same seeds.

## Scope

Every page is traversed in order. The signed computation determines
which page reaches the fixed readout. Each row has a finite table
and a length-dependent upper bound on the first readout. Repeated
access to a growing writable store and Turing universality remain open.
