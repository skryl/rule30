# Every sufficiently high carry ray sees the whole truth table

Start Rule 30 with **any nonempty finite patch between two blank tails**.
Follow right-moving rays, so a fixed coordinate `j` reads physical cell
`j+t` at tick `t`. Each tick changes its value by XOR with the OR of
the next two rays. Arbitrarily high storage bits on this one orbit
experience both a hold and a toggle, for both old values, and all three
distinct nonzero control pairs. Each of these eight events recurs with
**any simultaneous assignment to arbitrarily many higher raw storage
bits**.

For the [four-bit controller](../../compass/four/README.md) this applies to all
32,768 programs and all 16 starting data words. With the memory indexing
of `Rule30.CompassFourMemory`, every address from 15 onward qualifies.

## Where the two controls come from

Suppose the first 1 is at `a`. The left edge travels left at speed one.
For any adjacent pair of rays `j,j+1` with `j+15 ≤ a`, the eight ticks
satisfying

```text
a − 3 ≤ j + 2t ≤ a + 12
```

display all four possible pairs. This part allows **arbitrary** initial
cells to the right of the edge. For 00 the edge has yet to arrive. For
the other three values, start eight ticks before the pair first touches
the edge. In the left-moving frame the first fourteen cells determine
all relevant observations. The Lean kernel checks both crossing parities
and every one of the 8,192 prefixes beginning with 1. The proof
connects these packed computations to the physical spacetime cells.

## Why every stored word works

Fix a positive base delay `p`. Compare the original row with the
right-moving frame at delay `Uᵢ = p·2ⁱ`. Let `rᵢ` be the rightmost
difference. It exists because the right tail stays blank while the left
edge advances. The triangular update preserves that difference under
any further evolution. Shifting any observation time by `Uᵢ` therefore

* complements the raw bit at `rᵢ`,
* leaves every ray to its right unchanged.

Doubling the delay cancels the difference, so `rᵢ₊₁ < rᵢ`. At every
address with `rᵢ + 16 ≤ a` the pair to its right satisfies the crossing
lemma. At one of those crossing times `t`, sample at stride `Uᵢ`.
The controls stay fixed. For any positive word length `n`, exactly one
`m < 2ⁿ` yields the desired raw bits at `rᵢ,…,rᵢ₊ₙ₋₁` simultaneously at
time `t + m·Uᵢ`. Repeating after `2ⁿ·Uᵢ` gives the same observations.
To compute `m`, start at zero and add `2ᵏ` whenever requested bit `k`
is wrong. Each addition preserves all earlier answers.

The computation of `m` selects observation times only. No cells are
edited. This establishes simultaneous physical occurrences. It leaves
open how to choose a requested operation autonomously while preserving
the rest of a logical tape through successive updates.

## Checks

The main Lean statements are `Rule30.Transit.Front.pairs`, `Rays.finds`,
`Rays.unique`, `Rays.full`, `complete` and `memory_complete` in the
`Rule30/TransitFront*.lean` modules.

```sh
make orbit_fast
python3 -m research transit_front
python3 -m unittest discover -s tests -p 'test_transit_front.py'
```

The native replay checks both crossings for all prefixes. On a second
run, starting with a single live cell, it checks the first 4,113 rows
on rays −31 through 0. The four storage rays −16, −24, −25 and −27
show all 64 combinations of two controls and four stored bits, and a
second occurrence 2,048 ticks later. The general recurrence and
unbounded-address statements are Lean proofs.
