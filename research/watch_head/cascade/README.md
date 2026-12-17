# Two comparisons with a conditional change of balance

[The first equality test](../compare/README.md) now changes the
difference between two more natural numbers. The next test compares
**both complete updated amounts** and directs another write. The
process uses a single initial patch on an otherwise blank line.

1. Add one to B while preserving A. Compare the resulting amounts.
2. If equal, subtract one from V and leave U intact. Otherwise change
   U by one and leave V intact.
3. Compare the resulting U and V. Complement the first or second of
   two literal records according to that new result.

Each number can be arbitrarily large. The second pair has independent
ordered lengths and two low bits. Its update changes one low bit. No
carry across the lengths is needed for this operation. Later visits
restore the second pair to its original state. Feeding that modified
pair through arbitrarily many further operations remains open.

## An example with two different choices

```sh
make orbit_fast
python3 -m research watch_head_cascade 0 0 1 1
python3 -m research watch_head_cascade 0 2 1 1
python3 -m research watch_head_cascade 0 0 1 1 --flip b
python3 -m unittest discover -s tests -p test_watch_head_cascade.py
```

| Tick | First row | Second row |
| ---: | --- | --- |
| 0 | A=3, B=2 | A=3, B=4 |
| 512 | A=3, B=3 | A=3, B=5 |
| 1,493 | U=6, V=5, choose V | U=6, V=5, choose U |
| 1,503 | U=6, V=4 | U=5, V=5 |
| 3,574 | Unequal | Equal |
| 3,584 | Write 00 | Write 11 |

The first two examples have the same address, parity and scratch bits
before and after the B increment. They use different distances. The
third example is a **separate intervention** on the first row. It
flips only the newly written B cell at tick 512, site 4,081. This
exchanges both later choices. No such changes occur in the first two
examples.

## Encoding the two pairs

The four arguments are nonnegative delay a, gap g, length u and
length d, with d ≤ u. The optional bits X and K default to one.
At tick zero the [first pair](../balances/README.md) holds

```text
A = 2(a+u)+1
B = A+g−1.
```

The lap address selects B. After 512 ticks the amounts are A and
A+g. Thus equality has been created for g=0 and destroyed for g=1.
The freshly written parity site of B is the leading pulse on a tie.
Let R be the result of this first comparison. The leading packet
meets the comparison at T = 1,493 + 2,048a. The upper balances have
kept changing during the flight. R refers to the values at 512.

At T a different pair has values

```text
U = 4u + 1 + X
V = 4d + 1 − Y,     Y = 0.
```

In ten ticks the literal records become

```text
X' = X XOR (NOT R)
Y' = R.
```

The same two lengths are still present. For X=1 the instruction
decrements U or V. For X=0 it increments U on the low branch and
decrements V on the high branch. The other amount is unchanged in
full. V is always positive before this operation.

The newly written pair is bracketed by a one and a zero. Just one
more tick applies NOR to X' and Y'. This signal and the two lengths
produce the second equality bit Q. Indeed,

```text
U' − V' = 4(u−d) + X' + Y'
Q = [u=d] AND NOR(X',Y').
```

For ordinary inputs Q also simplifies to [u=d] AND X AND (NOT R).
At T + 11 + 22 + 2,048d the second gate sees the complement of Q at
site 1,024. Ten ticks later sites 1,018 and 1,019 have changed from
K, 0 to K XOR (NOT Q), Q. On this same row the first counts are
A+m and A+g+m with m = 1 + 2(a+d).

## Why the second comparison uses the lengths

At T+11 the receiver covers an interval about site 1,024. The leading
one of the next left packet is 22+2,048d to the left. The NOR site is
22+2,048u to the right. All sites strictly between them are zero. When
u=d the two signals meet exactly at 1,024. When d<u the left packet
reaches that site before the right side can affect it. The first
nonzero row of sites 1,023 through 1,025 from T+11 is 101 for a
match and 100 otherwise. The first comparison has the same three-site
test at its own center, starting at 512.

The [decoder](../../../Rule30/WatchHeadCascadeDecode.lean) recovers U and V
from **one row** at T or T+10. It applies a fixed local filter of
radius eleven or one, respectively. In the filtered row it searches
outward from 1,024. The left distance is 22+2,048d. The first one
on the right lies at one of four distances from 22+2,048u through
25+2,048u. Integer division by 2,048 gives both lengths, even when
the leading NOR site is zero. The decoder reads the two literal
sites from the unfiltered row. The network itself uses wave arrival
and the local rule.

With the first pair held fixed, u may be adjusted up to (A−1)/2
and d up to u. The [replay tests](../../../tests/python/watch_head/test_watch_head_cascade.py)
vary either length separately with all four low data bits and the
first pair fixed. Changing either distance breaks a match.

## The same receiver on every branch

The 18-cell writer works for **every right continuation**. Eleven
ticks after the comparison all cells below its outgoing NOR site
are independent of the comparison bit and of that continuation.
Only five sites below the writer can be reached in that time. A
finite kernel check handles these five for all possible neighbors.
A light-cone argument covers every other site.

The inverse compiler uses this fact to prepare the lower packet
through the first operation. Its receiver code depends on the
lengths, delay and data, and takes no comparison result as input.
The first address can be replaced at the collision without changing
the receiver or either length. Both stored records can also be
replaced together immediately after the write. In that diagnostic
run the second test still compares the two amounts decoded with
the replacement bits. The ordinary orbit needs no intervention.

## Repeats, checks and scope

A finite suffix restores on a power-of-two schedule. On each such
repeat the first two balances have grown together. The B increment
again preserves A, and the two comparisons run at translated sites.
The original U, V and the final records are restored at those repeat
times. They can change between them. There is no general feedback
mechanism here that sends the updated U and V back as the next U
and V. The final write also does not direct the first lap.

Import [WatchHeadCascadeRepeat](../../../Rule30/WatchHeadCascadeRepeat.lean).
The namespace is `Rule30.HeadCascade`.

| Modules | Main results |
| --- | --- |
| [Gate](../../../Rule30/WatchHeadCascadeGate.lean), [Shield](../../../Rule30/WatchHeadCascadeShield.lean) | `Gate.write`, `Written.emit`, `protect`, `Gate.preload` |
| [Flight](../../../Rule30/WatchHeadCascadeFlight.lean), [Meter](../../../Rule30/WatchHeadCascadeMeter.lean) | `Flight.arrive`, `Meter.detect`, `Meter.decision`, `difference`, `adjustment` |
| [Decode](../../../Rule30/WatchHeadCascadeDecode.lean), [Pair](../../../Rule30/WatchHeadCascadePair.lean) | `Encoded.decode`, `Opened.amounts`, `Updated.patch`, `Updated.written` |
| [Input](../../../Rule30/WatchHeadCascadeInput.lean), [Open](../../../Rule30/WatchHeadCascadeOpen.lean) | `Input.initial`, `Input.ready`, `Input.opened`, `Input.edited` |
| [Run](../../../Rule30/WatchHeadCascadeRun.lean), [Repeat](../../../Rule30/WatchHeadCascadeRepeat.lean) | `Input.compute`, `Input.stored`, `Input.through`, `Input.synchronized`, `Input.full` |

The [replay](watch_head_cascade.py) builds a finite row by an
independent bytewise inverse and sends it to the ordinary Rule 30
runner. It checks every tick in each detector window. The finite
tests cover 36 small parameter choices, diagnostic changes and
larger distances. The repeat statement is proved in Lean.
