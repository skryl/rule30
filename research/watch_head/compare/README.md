# An increment changes a full equality test

On one ordinary Rule 30 orbit, an operation adds one to B and leaves
all of A intact. A comparison of the **two full resulting amounts**
chooses one of two raw records X and Y to complement. Four ticks
after writing, a gate uses the selected record and ignores the other.
All three stages have single-site causal tests.

The [two amounts](../balances/README.md) keep growing. On the same
orbit the calculation repeats at translated positions, with a new B
write before each comparison. Each such comparison sees the same
difference between larger amounts. The input determines that difference
and the two record values. A general program still needs a way to
change them across successive returns.

## Run it

The arguments are the initial A, initial B, X and Y. Choose any
positive odd A, any B at least A−1 and any two bits. Both exteriors
are zero. The examples use X = 0, Y = 1.

```sh
make orbit_fast
python3 -m research watch_head_compare 3 2 0 1
python3 -m research watch_head_compare 3 3 0 1
python3 -m research watch_head_compare 3 4 0 1
python3 -m research watch_head_compare 3 2 0 1 --flip b
python3 -m unittest discover -s tests -p test_watch_head_compare.py
```

| Initial | After 512 ticks | Equality change | Written pair | Selected record | Output |
| --- | --- | --- | --- | --- | --- |
| 3, 2 | 3, 3 | False to true | 00 | Y | 1 |
| 3, 3 | 3, 4 | True to false | 11 | X | 0 |
| 3, 4 | 3, 5 | False to false | 11 | X | 0 |

The first and third rows have identical address, parity and scratch
registers before and after the increment. Their endpoint distances
differ. The detector resolves that difference directly.

## The first comparison

Write A = 2a+1 and B+1 = A+d. The proof allows any natural a and d.
It uses the same count decoder and the same alternating lap signal as
the original balances. At tick zero the address selects B. At tick 512
the B parity cell has changed, the A parity cell is unchanged, and the
new full amounts are A and B+1.

Call this last tick the launch. Let L and J+5 be the extreme set
sites there. The two counts give

```text
L = −1024(A+1)
J =  1024(B+2)
```

A prepared 18-bit packet starts at L+2102. Its low three bits are
Z XOR (X AND Y), X and Y. The remaining bits, including the leading
one at L+2119, are fixed. The gap to the upper records is empty.
The inverse compiler prepares this launch from a finite patch one
lap earlier. All ticks from that patch onward use Rule 30 alone.

The updated B site at J−15 is 1024d cells farther than the exact
collision distance. When d is zero it is a one. Otherwise no set
site arrives from that direction in time. A three-site observer at
1051 through 1053 records the approach. Start observing at tick 512.
If T = 512 + 981 + 2048a, then the three cells remain 000 until T−1.
The first nonzero pattern is 101 for equality, 100 otherwise. A
finite observer can therefore recognize this event without computing
T or counting out the distance. This is an arrival detector with a
fixed lead-in. Every allowed input produces an arrival.

Let R be the equality bit at launch. At T, the complement of R is
at 1052. The counts have continued changing during the flight, so
this is the answer for the launch values.

| Tick | Sites | Values |
| --- | --- | --- |
| T | 1035 through 1037 | Z, X, Y |
| T+10 | 1045 through 1047 | Z, X XOR (NOT R), Y XOR R |
| T+10 | 1049 | R |
| T+14 | 1049 | Z XOR (if R then Y else X) |

The output expression simplifies the physical read. With actual
written values U and V, that read gives Z XOR NOT (if R then V else U).
The [read theorem](../../../Rule30/WatchHeadCompareGate.lean) holds even if
both sites are replaced arbitrarily after the write. Setting Z to
zero reads the complement of the new value. Setting Z to one reads
the new value directly.

## What the sites control

The normal computation has no edits. Separate comparison runs show
which sites supply which decisions.

* On a tie, replace only the newly written B bit at launch. This
  changes the detector bit and exchanges the two possible writes.
  The additional marker behind B can affect the later diagnostic
  read, so the claim about this edit ends at the two-record write.
* At T replace only 1052. Either value directs the expected write
  for every X, Y and Z.
* At T+10 replace either or both records. The output responds exactly
  to the addressed one.

The replay options are `--flip b` for the first experiment,
`--flip compare` for the second and `--flip x` or `--flip y` for
the third. The replay samples the edited tick before applying the edit.

## Every proved return

The frame moving right by one site per tick has a finite rightmost
one. Each finite suffix ending there restores after a sufficiently
large power of two. Here the suffix includes the whole prepared
program back to the receiver. The proof uses an explicit, very loose
power-of-two bound. For each indicated offset of 1024m ticks the
following statements hold on the original orbit.

1. Before the new write, a whole-row decode gives A+m and B+m.
2. After 512 ticks it gives A+m and B+m+1. The B parity site is
   complemented again. Every larger m in this schedule still has
   the same equality change as in the first operation.
3. The first detector, write and read repeat with their sites
   translated right by 1024m. The receiver recovers X, Y and Z.
   The two single-site controls and the post-write substitution
   test hold on each repeat.

The actual leftmost one moves left. Restoring a suffix restores the
earlier receiver, without clearing the extra storage to its left.
The moving receiver measures the invariant difference. Its repeat
does not range across the entire enlarged interval. Neither the
output nor the record just changed controls which balance gets the
next unit. That feedback and independently programmable changes of
the two balances remain open.

## Verification

Import [WatchHeadCompareCycle](../../../Rule30/WatchHeadCompareCycle.lean).
The namespace is `Rule30.HeadCompare`.

| Modules | Main result |
| --- | --- |
| [Compare](../../../Rule30/WatchHeadCompare.lean), [Approach](../../../Rule30/WatchHeadCompareApproach.lean), [Arrival](../../../Rule30/WatchHeadCompareArrival.lean) | `Path.first` and `Path.arrival` prove the approach and collision by induction at arbitrary distance. |
| [Gate](../../../Rule30/WatchHeadCompareGate.lean), [Use](../../../Rule30/WatchHeadCompareUse.lean) | `Offered.write`, `Offered.redirect`, `Saved.test` and `Path.result` verify the local gates in the kernel. |
| [Counts](../../../Rule30/WatchHeadCompareCounts.lean), [Start](../../../Rule30/WatchHeadCompareStart.lean), [Result](../../../Rule30/WatchHeadCompareResult.lean) | `Case.initial`, `Case.launch`, `Case.account`, `Case.first`, `Case.outcome` and `Case.on_tie` connect the compiled input with the physical sites. |
| [Replay](../../../Rule30/WatchHeadCompareReplay.lean), [Cycle](../../../Rule30/WatchHeadCompareCycle.lean) | `Case.same_orbit`, `Case.growth`, `Case.signal`, `Case.decision`, `Case.consumed`, `Case.switch_at_write` and `Case.switch_at_test` apply to all the indicated returns. |

The [tests](../../../tests/python/watch_head/test_watch_head_compare.py) independently replay
48 small inputs, their site substitutions, larger pairs with matching
parities and an independent Python comparison. These finite checks
cover the first visit. The infinite repeat is a mathematical proof.
