# A zero test controls a second binary register

Load two independent binary words A and B. A single Rule 30 orbit
performs the following operations for any positive widths.

1. Decrement A, wrapping zero to all ones.
2. At an intervening pair of cells, write **01 if A was zero** or
   **10 otherwise**. Both branches start this write at 11.
3. Use the second cell to keep B unchanged on zero and decrement B
   otherwise. Subtraction on B also wraps.

That second cell is a literal zero flag. It is also an exact test of
whether the **updated** A is all ones. The old input, both updates
and the flag can be read on all later passes. A comparison starting
with a change to just one physical cell reverses the operation on B.
One such comparison works for every positive width, including any
number of leading zeros beyond the supplied B.

[Physical theorem](../../../Rule30/ForwardBorrow.lean) ·
[Branch](../../../Rule30/ForwardBorrowBranch.lean) ·
[Arithmetic](../../../Rule30/ForwardBorrowArithmetic.lean) ·
[Replay](forward_borrow.py)

## Example

```sh
python3 -m research forward_borrow 0000 0011 --trace --flip
python3 -m research forward_borrow 0100 0011 --trace --flip
```

The command line prints whole numbers with the high bit first.
Individual pairs in the trace are printed **low cell first**.

| A | B | Updated A | Flag pair | Updated B | B after the comparison flip |
| --- | --- | --- | --- | --- | --- |
| 0000 | 0011 | 1111 | 01 | 0011 | 0010 |
| 0100 | 0011 | 0011 | 10 | 0010 | 0011 |

The last column is a separate experiment. The ordinary computation
uses no intervention, external control or restart.

## How one pair works

Ray `j` is the physical site `t−j` at tick `t`. Packet `i` uses rays
`26+76i` and `40+76i`. Let `d=(x,y)` be the loaded pair and let
`s` be the incoming selector. A set selector addresses the second
cell. A clear selector addresses the first. The header bits supply
their AND to start. The arithmetic examples use header 00.

| Stage | Two raw cells in order |
| --- | --- |
| Original | Complements of both loaded bits |
| First write | Toggle cell s |
| Both writes | Toggle the opposite cell, giving (x,y) |
| Intermediate | (x, (s OR x) XOR y) |
| Final write | Toggle cell s again |

The final pair is `d+1 modulo 4` for s = 0 and `d` for s = 1.
The first written value survives the opposite write. Its value,
`x` for s = 0 and `y` for s = 1, determines the next selector.
The final write on one pair and first write on the next occur on
the **same row**. See [sequence](../../../Rule30/ForwardBorrowClock.lean).

To store a word use pairs `(x,1)` in order from the least significant
bit. Interpret a clear selector as an incoming borrow. Then a borrow
toggles x and propagates precisely when x was zero. Once the borrow
clears, every subsequent pair in this word is preserved. At every
width k, including zero, the physical readings obey

```text
updated word + incoming borrow = loaded word + 2^k · outgoing borrow
```

Use a single `(1,0)` pair as the separator between the two words.
Its intermediate pair is 11 regardless of the incoming borrow.
A borrow out of A toggles the low cell and produces 01. No borrow
toggles the high cell and produces 10. The resulting high cell is
the selector for the first digit of B.

## Chronological readings

One sweep replays every pair through n. In increasing physical
time it displays results in descending index order, four ticks apart.
The times below are independent of the initial bits.

```text
width(n)   = 259 + 100n
stamp(n,i) = 2^width(n) − (4i + 6)      for i ≤ n
```

At `stamp(n,i)` read the final pair. Two ordinary ticks later read
the intermediate pair, three ticks later the loaded pair, four ticks
later the first write and six ticks later the original pair. These
raw cells may change between the specified readings.

To follow the computation **forward** from any starting sweep N,
take `j=N+3i` and use these successive times.

| Stage at pair i | Physical tick |
| --- | --- |
| Original | stamp(j,i) + 6 |
| First write | stamp(j+1,i) + 4 |
| Both writes | stamp(j+2,i) + 3 |
| Intermediate and next original | stamp(j+3,i) + 2 |
| Final write and next first write | stamp(j+4,i) |

[ForwardBorrowClock](../../../Rule30/ForwardBorrowClock.lean) proves strict
ordering and both overlaps. A word is read serially across the
specified dates. There is no claim that all its output digits occupy
the same row.

## Tests of causation

[Two separate comparisons](../../../Rule30/ForwardBorrowCausal.lean) may
start on any ordinary sweep.

* At the loaded pair, replace either or both cells arbitrarily. The
  new pair undergoes the conditional increment. The next first write
  depends exactly on the replaced value at address s.
* At the intermediate pair, replace either or both cells arbitrarily.
  The final operation still toggles exactly cell s. On the separator,
  the resulting high bit alone selects the next first write.

Each statement applies at every subsequent report of that pair.
After two or three more ticks, respectively for the intermediate
or loaded comparison, the full earlier window returns with the
substituted values. All earlier rays are protected at every tick.

For an unlimited continuation, choose one comparison sweep n and
the separator i once. A second finite preparation agrees with the
ordinary run on all `width(n)` rays at all times. At `stamp(n,i)+2`
it supplies the exact intermediate row even beyond this window.
The two prepared orbits differ there at **one physical site**.
Follow the usual first-write clock shifted forward by `2^width(n)`.
The first orbit keeps B whenever the second decrements it and
conversely. The differing register results persist at every positive
precision. Changing only the low intermediate bit leaves all of these
word results identical. See [the handoff](../../../Rule30/ForwardBorrowFuture.lean),
[exact_switch](../../../Rule30/ForwardBorrowCounter.lean) and
[one_physical_site and switched](../../../Rule30/ForwardBorrow.lean).

## Construction and checks

In ray order a forward tick is
`H(x)[j] = x[j] XOR (x[j−1] OR x[j−2])`, with missing bits zero.
Let T solve this equation from low to high. The first W rays return
after `2^W` forward ticks, so a sample at `2^W−r` agrees there with
`T^r` when `r≤W`. The replay uses this identity to reach the first
sample and then takes consecutive forward steps.

The four header cells are `uv10`. Each packet starts with 22 fixed
cells. The following 54 cells include a and b, the complements
of its loaded x and y.

```text
1010011001011101101011 a0100111011101b000111111011000000010100010100110000101
```

A scan remembers the preceding two output bits. States 0, 1 and 2
represent 00, 10 and 01 with 11 also represented by 2. The first
three scans enter a packet with states 002 or 212 for selector 0,
and 022 for selector 1. The following four incoming states can be
arbitrary. At the end of the packet, the first four states are 1212
and the last three encode the next selector. This holds under each
separate substitution described above. The two local proofs are
[ForwardBorrowCore](../../../Rule30/ForwardBorrowCore.lean) and
[ForwardBorrowRepeat](../../../Rule30/ForwardBorrowRepeat.lean).

Four forward steps with those boundary states prepare the remaining
stock. Thus four scans expose the next raw packet and all its unused
successors. The input contains the finite list followed by copies of
`(0,1)`, which transmit the selector unchanged. The default stock
obeys a recurrence of memory 84, bounding onset plus period by
`2^84`. The [tail](../../../Rule30/ForwardBorrowTail.lean) and
[encoding](../../../Rule30/ForwardBorrowEncoding.lean) give one fixed periodic
left background and a zero right background for all inputs.

```sh
lake build Rule30.ForwardBorrow
python3 -m unittest discover -s tests -p test_forward_borrow.py
g++ -O3 -march=native -std=c++17 tests/native/forward_borrow_replay.cpp -o /tmp/borrow
/tmp/borrow --direct
```

The native check solves the forward equation independently. It tests
243 preamble cases, 64 local replacements, all 64 two-packet inputs
and 512 substitutions. It also checks four increasing samples over
`2^28` literal forward ticks on 80 rays for header 00 and first loaded
pair 11. This prefix returns sooner than the uniform bound.

**Limit.** The initial word widths are arbitrary. The order of the
records is fixed and the transmitted state is one bit. The later
passes replay the same arithmetic. A controller that repeatedly
decrements the new value of A or B, branches on it and preserves
the other word indefinitely remains open.
