# Can Rule 30's center eventually repeat?

**The general case remains open here.** Start with a single black cell at position 0 on an otherwise white infinite line. Let `c(t)` be the bit at that same position after `t` steps. [Wolfram Prize Problem 1](https://rule30prize.org/) asks whether there are integers `T ≥ 0` and `p > 0` with `c(t+p) = c(t)` for **every** `t ≥ T`. A long repeating stretch in a finite simulation cannot certify that condition.

[All three problems](PRIZES.md) · [New counts and spacings](HIGH_NOTES.md) · [Spatial lifting bounds](LIFT_NOTES.md)

## Constraints that still leave period two open

If the center eventually alternates from tick T onward, the left
neighbor must display `0 111111111 0 111 0` or
`0 111111111 0 11111 0` arbitrarily late. For every N the first
bounding zero occurs at some t ≥ N satisfying both upper bounds

- `t ≤ max(4N + 66, 4T + 466)` by [the gap proof](Rule30/PrizeGaps.lean),
- `35t ≤ 124 max(N, T + 100) + 3112` by [the strip proof](Rule30/PrizeFive.lean).

Take the earlier of the two witnesses. The [original
argument](Rule30/CenterAlternating.lean) also allowed seven ones in the
second run. A width-17 calculation after 29 pairs excludes the
corresponding gap after a run of nine. The second bound uses a strip
of temporal period 10 and spatial period 155 to control how long the
nine-bit runs can continue.

[Irreversible restrictions](Rule30/PrizeThree.lean) also exclude two
patterns after some finite time. List the lengths of successive runs
of ones on the left, bracketed and separated by individual zeros.
Neither eight consecutive fives nor the string `5,9,5,9,5,9,5` can
recur arbitrarily late. Seven consecutive nines after T force all
subsequent run lengths to be five or nine, with a nine immediately
followed by a five arbitrarily late.

An independent [integer formulation](PRIZE_HIT.md) asks whether every
positive starting value eventually reaches a multiple of four.
[The reduction](Rule30/PrizeBoundary.lean) proves that a positive answer
would rule out period two. The [Fibonacci count](Rule30/PrizeSurvivors.lean)
bounds how many integers survive a finite number of steps. Exceptional
integers are still possible.

[The 14-cell channel](PRIZE_CHANNEL.md) accepts **every** sequence
of gaps three and five with isolated threes. The proof constructs a
path of windows for each such sequence. This tests the neighbor
condition against Hallee's right channel. The remaining question is
whether any allowed path matches a finitely supported left half.

[The four-step preimage bound](Rule30/PrizeLiftFour.lean) concerns spatial
periodicity of an entire row. If a row after four ticks has spatial
period p divisible by 24, its starting row has spatial period 2p.
[Five ticks can fail](Rule30/PrizeLiftLimit.lean) already for p = 24.
The [finite-interval version](LIFT_NOTES.md) helps exclude isolated
bursts in a temporal period.

## What the proofs exclude

The results below apply after any finite transient. Most of their lemmas apply more generally to any fixed column of any configuration with a leftmost black cell, even if the right side is infinite.

| Lean theorem in `Rule30.Center` | Consequence |
| --- | --- |
| `center_short` | Any periodic tail must contain arbitrarily late runs of 1 to 8 ones bracketed by zeros. This rules out constant tails. |
| `center_gap16` | It must also contain arbitrarily late runs of 1 to 16 zeros bracketed by ones. |
| `center_high_plateau_fast` | A repeating block of the form `1^h w` is impossible when `h ≥ 7n + 2 − ⌊n/5⌋` and `length(w) ≤ 4n` for some natural number `n`. The intervening bits are arbitrary. |
| `center_sparse_burst` | For every nonempty word `w` starting in 1, the block `0^h w` cannot repeat forever if `h ≥ Burst.separation (length w)`. This bound is explicit and very large. |
| `center_zeros_fast` | Every period of length at least `Zeros.span k` contains at least `k + 3` zeros. The first thresholds are 24, 67, 186, 510, 1385 and 3750. |
| `center_span_bound` | With at most k ones the period is shorter than `Spacing.span k`, computed by k iterations of the separation bound. |
| `center_low_weight` | Every periodic block of length `p ≥ 8 · 3^k` must have at least `k+1` zeros. For example, at least four zeros are required if `p ≥ 216`. |
| `center_catalog` | Each of 50 listed blocks of lengths 8, 10, 11, 12, 13 or 14 is impossible as a repeating tail. The length-8 entries are `10000000`, `11000000` and `11111110`. |

The first two conditions concern the existence of some short runs in each repeated cycle. They allow other runs to be much longer. The catalogue excludes particular words and their rotations, since the starting time is arbitrary. It does **not** rule out every word of any of those lengths. In particular, a tail alternating between 1 and 0 is still unresolved by these arguments.

## Why the right neighbor matters

Write the neighborhood of the observed cell as `l, c, r`. Rule 30 gives

```text
c(t+1) = l(t) XOR (c(t) OR r(t))
l(t)   = c(t+1) XOR (c(t) OR r(t))
```

Two adjacent columns that repeat forever with the same period would force every cell farther to their left to repeat with that period. Recover those cells by applying the second identity successively farther left. This contradicts the leftmost black cell moving one step left per tick. The formal proof `conflict` also bounds how soon the left neighbor must break a proposed period.

At a high sample of `c`, the OR is already 1. At a low sample, it equals `r`. So if `c` repeats, it is enough to show the right neighbor has a repeating response **on just the low samples**. This would make `l` periodic too.

Nine high samples in a row force the next two cells on the right to be 0 and 1 at the end. This fixes the behavior of the right neighbor throughout the following gap, which explains the first run bound. Longer plateaus build an alternating strip that protects the response against disturbances from farther right.

For the zero-run bound, `CenterSparse.lean` considers all 16,384 possible states of the 14 cells to the right. If every sufficiently late gap has at least 17 zeros, a finite sequence of four checked sets forces a predictable delay before the right neighbor turns on in each gap. A deviation from the predicted delay moves the state into an earlier set. There are only finitely many such moves. The proof covers gaps of unbounded length using a set closed under a zero step.

For particular words, `CenterCycle.lean` checks sets of possible right prefixes at cycle boundaries. A proposed set must either force a transition to a previously excluded set or force a specific response on every low sample and return to itself. Some entries use two copies of the proposed word so the response can take twice as long to repeat. The exterior bit beyond the prefix is free at **every** step. Lean checks both choices using bit-parallel preimages in `CenterMasks.lean`. This is why the conclusion covers the infinite line.

## How many zeros must occur?

At arbitrarily late times, the column on the left disagrees with its proposed period. Such a disagreement requires a zero in the observed column. The plateau argument forces additional zeros in a family of disjoint intervals before this one. [Spatial periods and the weight of a temporal cycle](LIFT_NOTES.md) gives the argument, the improved isolated-burst bound, and a separate theorem on tracking a spatial period two steps backward.

## Checking an example

Run `python3 center_certificate.py 10000000 --depth 12` to reproduce a set of hints. Build `Rule30.CenterCatalog`, `Rule30.CenterSparse`, `Rule30.CenterBurst` and `Rule30.CenterWeight` with Lake. For a concrete entry, run Lean on the following file.

```lean
import Rule30.CenterCatalog
import Rule30.CenterSparse
import Rule30.CenterBurst
import Rule30.CenterWeight

open Rule30 Rule30.Center Rule30.Center.Cycle

example (s : Nat) : ¬ Cycles (run Counter.one s) 0 (digits "10000000") :=
  center_catalog s (by decide)

#print axioms center_catalog
#print axioms center_gap16
#print axioms center_low_weight
#print axioms center_high_plateau
#print axioms center_sparse_burst
```

The finite inclusions in the catalogue and the gap bound are proved with `decide +kernel`. Search output is only a source of candidate certificates.

## Related work

- Erica Jen, [Global properties of cellular automata](https://doi.org/10.1007/BF01010579) (1986), Theorem 2b, on the obstruction to multiple periodic columns.
- Johan Kopra, [A natural class of cellular automata containing fractional multiplication automata, Rule 30, and others](https://arxiv.org/abs/2202.13809), Theorem 3.5 and Problem 4.8, on the difference between observing two columns and observing one.
- David Lee Condrey, [Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431) (2026 preprint), on excluding period one.
