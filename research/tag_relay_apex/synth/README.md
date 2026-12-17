# Fixed-alphabet synthesis at the Apex register

A single array of 816 symbols can implement **any function from 16 phases
to 16 phases** in 21,715,392 Rule 30 ticks. Every symbol selects one of
three fixed physical returns, each taking 26,612 ticks at the same origin.
The array depends on the function alone. The phase that actually enters
the array is free.

[The bridge](../bridge/README.md) supplies a much faster way to
perform a whole table when unrestricted bridge programs are available.
The point here is to minimize the alphabet, synchronize every symbol,
and minimize the number of irreversible phase transitions. A separate
compiler below uses only the primary return to realize all permutations.

## Three letters suffice

The three programs are `Bridge.even`, `Bridge.odd` and `Bridge.drop`.
Reading across a row gives the new phase for inputs 0 through 15.

| Letter | Images |
| --- | --- |
| E | 0 1 6 10 13 2 15 9 7 14 11 8 4 12 5 3 |
| O | 13 8 1 3 10 9 12 15 4 11 2 0 6 14 5 7 |
| D | 5 3 13 7 11 2 6 3 1 4 10 14 12 8 0 15 |

E and O are permutations. D identifies phases 1 and 7, losing just one
distinction. All three operate under the same `Ready` contract and
return with an arbitrary further western tape in place.

The lookup in `Trio.deck` consists of 21 words of length 51. One acts as
the identity, six act as transpositions and fourteen as directed merges.
Each word starts with the indicated letter and continues with 50 binary
choices between E and O, low bit first. To verify all 512 combinations of
operation and endpoints, it suffices to check the 21 actions, followed by
two endpoint tests per nontrivial choice. Split a word into a prefix P
and an invertible suffix S. If P followed by S changes the pair S(a),
S(b), then S followed by P changes the pair a,b. Applying S to both sides
and cancelling proves this even when P starts with D.

The words were found by matching 24-letter forward and backward
permutations across a three-letter middle section for swaps. For a
directed merge, first complete D to a permutation by sending one of its
colliding inputs to the missing image 9. Search for an identity starting
with that completion and two binary letters, followed by two 24-letter
halves. Restoring D gives the corresponding merge. Cyclic rotations of
these solutions cover all pairs. The finite certificates are checked in
Lean independently of how they were found.

To install a table f, visit its 16 inputs in order. At input i let a
be its phase after the previous slots and b be f(i).

* If b is fresh, swap a and b. Equal endpoints use the neutral word.
* If b already occurs among the assigned outputs, merge a into b.

The invariant says assigned outputs stay correct and every unassigned
input still has a phase distinct from every other input. Thus a merge
never has equal endpoints. The result has 16 slots of 51 symbols each.

## Two optimality results

1. Every occurrence of D can reduce the number of distinct outputs by
   at most one. E and O preserve this number. The compiler uses exactly
   16 minus the image size occurrences of D. This is optimal among
   scripts over this alphabet, with arbitrary script lengths.
2. Two fixed maps on the same 16 phases cannot generate all maps. One
   must be singular to generate a constant. Any word inducing a
   permutation contains only injective letters, since an injective
   prefix on a finite set is onto. Permutation words over the remaining
   letter commute. The swaps of 0 with 1 and of 1 with 2 do not commute.

The second statement concerns complete 16-state transitions at each
symbol boundary. It places no restriction on encodings that keep
additional state between symbols, including a decoder for binary words.
Likewise D counts loss of phase distinctions, without asserting anything
about equality of full rows.

## Western spins alone

The primary return with k extra spins acts by
`turn k i = (arrive i + k) mod 16` and takes `16692 + 86*k` ticks.
A meet-in-the-middle search over six turns on each side found a
12-return word for every transposition and the identity. The total spin
count of each selected word is at most 85. The kernel checks all actions,
lengths, costs and spin parities in `Synth.exchange_spec`.

For a permutation, fix each of the first 15 images by one such swap.
The sixteenth is forced by injectivity. The resulting 180 returns have
at most 1,275 spins. An identity of 24 returns fills the remaining
budget to 1,366 or 1,367 spins, for a total of 204 returns. Eight short
identities cover all even residues modulo 16. Adding any multiple of
16 to one spin count preserves its action.

The two resulting times are 3,522,644 and 3,522,730 ticks. The sign
distinction has a simple explanation. The primary arrival is even and
one extra spin is a 16-cycle. Hence the sign of a whole word is given by
the parity of its spin sum. Its duration divided by two is 8,346 times
its length plus 43 times that sum. Equal durations therefore force equal
signs within this family.

## Physical checks and scope

A short replay with input 1 or 7 and the common program DEO gives phases
3, 10 and 2 at ticks 26,612, 53,224 and 79,836. The 12-return exchange
of 0 and 1 yields phase 1 from 0 at tick 206,066. A larger raw check
uses the complete 51-letter merge from 2 into 7. The two input
trajectories first agree at the eighth return, entering phase 3.
The replay inspects all 51 stationary shells and a 54-bit continuation at tick 1,357,212. There
are no interventions after installation. The full 816-letter statement
follows by composition in Lean.

Each symbol selects a complete physical return. The western tape is
computed from the symbol sequence using the return loaders. This supplies a finite-state
controller with future program support. An unbounded tag queue that
supplies its own later symbols still needs a separate construction.

## Reproduction

```sh
lake build Rule30.TagRelayApexMinimal
python -m research tag_relay_apex_synth
python -m research tag_relay_apex_trio
python -m unittest discover -s tests -p test_tag_relay_apex_synth.py
python -m unittest discover -s tests -p test_tag_relay_apex_trio.py
APEX_TRIO_FULL=1 python -m unittest discover -s tests -p test_tag_relay_apex_trio.py
```

The orbit checks use `orbit_fast` and `preload_fast`. The main Lean
roots under `Rule30.TagRelay.Apex` are `Synth.correct`, `Synth.send`,
`Rank.script`, `Trio.correct`, `Trio.geometry`, `Trio.optimal`,
`Trio.send`, `Trio.packet` and `Minimal.alphabet`.
