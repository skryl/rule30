# Recurrent selective writes with literal data

`Rule30.TappedPrefix` is the Lean entry point. The results are in
`Rule30.Ruler.Tapped.Flow`. They use the existing ruler and its fixed
20-cell periodic background on both sides. A finite initial patch is
the only input. All times below are measured from that initial row.

## What one operation does

The increasing tap numbers in group j are 2j, 2j+1, 2j+2. Call
the cells A, B, D. One local period is P(j) = 384 × 4^j ticks. The
next group starts at D, the exact same moving cell at the exact
time of the write. A true A toggles B and leaves D fixed. A false
A toggles D and leaves B fixed. There is no polarity adjustment.
In particular, with x the entry value of A and d the value of D
immediately before the selected write, the next selector is

    x' = d XOR (NOT x).

The identity holds on every step of an infinite walk from every
admissible initial phase. It is a statement about raw cells.
`performed` and `feedback` give the individual identities.
`coupled` tests dependence by changing A at the read while holding
every other tap fixed. Both results reverse and the next operation
changes destination. This diagnostic can change intervening non-tap
cells in the finite phase code. The actual walk has no interventions.

A, B, D complement after 1, 2, 4 local periods respectively. The
first tap therefore fixes which of the two odd strides 1, 3 makes
the change of B equal A. Over four residues the XOR of the changes
of B and D has odd weight. It is constant on at least one of the
two B classes. Adding four to the stride complements the D change
only. This proves that one stride from 1, 3, 5, 7 works at a fixed
guard value of B. See `Tracks.direct` in `TappedDirect.lean`.

The entry and following ten samples determine the setting. It is
invariant under all local phase rotations. A read comes 20 periods
later if the stride is below five, otherwise 16. Add two periods
when B differs from its guard. This always restores A and arms B.
The stride then gives the write. Each operation takes 21, 23 or
25 local periods. These intervals specify how to read the orbit.
No instructions are supplied to Rule 30 after time zero.

## Arbitrary input and fixed deadlines

* `data w` sets every initial tap through the length of w to the
  corresponding literal bit. Only initial values are used for
  loading. `first_change` proves that the first differing input bit
  flips the corresponding selector or delay and fixes all earlier
  decisions.
* `load w` sets the even taps to the literal word w. The interleaved
  odd taps synchronize the first length(w) writes. Each takes exactly
  23 local periods. The j-th write therefore finishes at tick
  23 × 384 × (4^(j+1) − 1) / 3. The same deadlines work for all data.
  `changed` proves that changing the first differing data bit changes
  the destination at that index, with identical earlier destinations
  and identical completion time.
* `program ops` prescribes the destination word directly. `canonical`
  proves this row is exactly `load (literals ops)`. Thus one encoding
  covers both uses. The finite patch is `phase k` with k < 4^n for
  a word of n synchronized bits. `Ruler.finite` bounds its support by
  [14 − 768k, 14]. There is no search for a favorable starting tick
  on a running instance.

The key invariant is triangular. Increasing k by 2^i complements
the i-th bit, both for the raw tap word and the interleaved selector
and delay stream. Every shorter prefix is preserved. The proof in
`TappedWords.lean` gives a sequential inverse and proves the map
is bijective at every finite width. The same argument handles the
guard bits for fixed deadlines.

## Changing memory on the same run

Launch the same observation at 0, 35P(n), 70P(n), ... for a word
of n synchronized bits. `autonomous` and `disjoint` prove that
each round repeats the prefix, then carries out the first new write
before the next launch. Its destination alternates on successive
rounds. The selectors further along the walk keep changing.

More precisely, read the higher raw taps starting at 2n at each
launch. In order, the first differing bit between two such words
changes exactly the corresponding selector or delay of that round,
preserving the earlier ones. This is `memory`. Both the higher raw
word and the corresponding stream of decisions run through all
b-bit prefixes exactly once per 2^b rounds for every b. See
`changing`, `rolling`, `distinct` and `recurrence`. Rounds are
observations of one orbit. Long continuations can overlap later
launches.

## Reproduce

    python3 -m research tapped_flow 111 --diagnostic
    python3 -m research tapped_flow 100 --program --rounds 4
    python3 -m research tapped_flow 11 --diagnostic
    python3 -m unittest discover -s tests -p test_tapped_flow.py

The final command-line example starts at phase zero and the second
diagnostic changes the single cell −4. The Python simulation caches
the exact suffix through the last requested tap, using its proven
period. Diagnostics alone operate on a copy.

This gives a synchronized finite program prefix and a changing,
unbounded sequence of further choices. The higher memory follows a
triangular counter. There is no general write-back to a lower tap,
no proved universal instruction set and no autonomous halt signal.
The prescribed observation scheme is external.
