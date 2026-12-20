# A passive five-state processor in Rule 30

A binary Rule 30 row can carry a five-state register through an arbitrarily
long finite sequence of two commands. Both are permutations. Together they
generate the 60 elements of the alternating group A₅, the group used for
width-five branching programs. The raw commands have different widths and
state-dependent delays. A compiler that selects instructions from input
bits must account for both.

[Lean checks the ordinary forward orbit](../../../Rule30/ComplexityPhysical.lean).
The initial row is a fixed twelve-cell seed followed by the raw instruction
words. Every cell outside that patch is zero. A word of width W occupies
W+12 bits. There is no prefix-dependent rewind of later command data.

## The register and clock

Ray n at tick t is the ordinary cell at site t−n. A trit at cut n records
the two cells on rays n−2 and n−1. It equals 2 when the second cell is high.
When the second cell is low, it equals the first cell. A marker below lists
trits over successive ticks in chronological order.

| State | Marker | X destination | X pulses | Y destination | Y pulses |
|---|---|---:|---:|---:|---:|
| 0 | `20012201220122002121201212` | 1 | 42 | 2 | 122 |
| 1 | `2002121212220` | 2 | 42 | 1 | 122 |
| 2 | `212012` | 3 | 41 | 3 | 119 |
| 3 | `200202000202` | 4 | 42 | 0 | 121 |
| 4 | `20020200212` | 0 | 41 | 4 | 119 |

One pulse is the trit sequence `200212201220`. A raw command receiving a
marker produces the indicated number of whole pulses followed by its next
marker. Any number of earlier pulses passes through each field and returns
the field to its original raw bits after each twelve-tick cycle. This is why
the words can be concatenated literally. The proofs carry the entire unused
suffix forward.

The initial rays 0 through 11 hold the bits of 2884, least significant bit
first. At cut 12 this gives state 2. The third trit of a returned marker is
hot exactly in state 2. Thus after P pulses a single ordinary cell at tick
12P+2 and site 12P+2−11−W reports whether the final state equals 2.
For an empty word it is high at tick 2 and site −9.

## Raw fields

Each command is written as a sequence of five fields. The lengths 14,
20, 34, 48 and 62 correspond to digits 0 through 4.

| Digit | Bit width | Least significant bit first |
|---|---:|---|
| 0 | 14 | `0x3e28` |
| 1 | 20 | `0xf8ba8` |
| 2 | 34 | `0x3e2f18ba8` |
| 3 | 48 | `0xf8bc62f18ba8` |
| 4 | 62 | `0x3e2f18bc62f18ba8` |

* X is `222212112222212121212112`, occupying 690 rays.
* Y is `212312044121112212112` followed by two copies of X, occupying
  2,018 rays in total.

[Board locality](../../../Rule30/ComplexityBoard.lean) makes equal-width
alternatives useful for input programming. Replacing an earlier word with
one of the same width, or replacing an arbitrary later word, preserves
every initial bit of the selected segment. If each segment selects between
two equal-width alternatives according to one Boolean input, each raw site
is a constant, an input bit, or its negation.

## Finding the second permutation

The first permutation is a five-cycle. Powers of that cycle and previously
known affine transformations of the five states generated only 20
permutations. To search for another generator, track the first departure
from the clock in single ticks rather than discarding fractional pulses.
Retain a bounded prefix of the changed marker, including its phase on the
clock. In the discovery run the cap was 25 trits and the legal continuation
window was 11 trits. A search state assigns each retained profile the label
it reaches after enough copies of X, or marks it unavailable.

Prepending a raw field pulls this assignment backwards through that
field's transition table. If fewer than five labels remain, no further
prepending can recover a permutation. Searching the surviving assignments
found the 21-digit prefix of Y. The independent replay below starts from
the five displayed markers directly and only uses legality of five-trit
windows. The proof does not depend on completeness of the search.

## Checks and scope

The [open-edge checker](../../../Rule30/BobbinLogicTailPrimeCheck.lean)
splits each longer field into short pieces and checks every relevant
continuation. Its [X](../../../Rule30/BobbinLogicTailPrimeX.lean) and
[intermediate Y](../../../Rule30/BobbinLogicTailPrimeZ.lean) certificates
are evaluated by the Lean kernel. An independent Python replay enumerates
the legal five-trit edges from all ten-bit binary light cones.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime.py
lake build Rule30.ComplexityPhysical
~~~

The microcode establishes a finite-state resource. Balanced words allow a
common output time and site. An initially supplied program still limits the
number of commands, and state 2 can occur before the final read. This
construction by itself supplies neither an all-time halting alarm nor
unbounded working memory.
