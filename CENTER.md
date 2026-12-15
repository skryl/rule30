# Can Rule 30's center eventually repeat?

**The general case remains open here.** Start with a single black cell at position 0 on an otherwise white infinite line. Let `c(t)` be the bit at that same position after `t` steps. [Wolfram Prize Problem 1](https://www.wolframprize.org/) asks whether there are integers `T ≥ 0` and `p > 0` with `c(t+p) = c(t)` for **every** `t ≥ T`. A long repeating stretch in a finite simulation cannot certify that condition.

[New counts and spacings](HIGH_NOTES.md) · [Earlier lifting bounds](LIFT_NOTES.md)

## Constraints that still leave period two open

If the center eventually alternates from tick T onward, its left neighbor
must contain nine consecutive ones, a single zero, then exactly three,
five or seven consecutive ones, with zeros bracketing the pattern.
For every N, the first bounding zero must occur at some tick from N to
8N + 11T + 277. This is a necessary condition. See
[the period-two proof](Rule30/CenterAlternating.lean).

[The three-step preimage bound](Rule30/CenterLift3.lean) concerns spatial
periodicity of an entire row. If a row after three ticks has spatial
period p divisible by 24, its starting row has spatial period 2p.
This does not establish temporal periodicity of an individual column.

## What the proofs exclude

The results below apply after any finite transient. Most of their lemmas apply more generally to any fixed column of any configuration with a leftmost black cell, even if the right side is infinite.

| Lean theorem in `Rule30.Center` | Consequence |
| --- | --- |
| `center_short` | Any periodic tail must contain arbitrarily late runs of 1 to 8 ones bracketed by zeros. This rules out constant tails. |
| `center_gap16` | It must also contain arbitrarily late runs of 1 to 16 zeros bracketed by ones. |
| `center_high_plateau_fast` | A repeating block of the form `1^h w` is impossible when `h ≥ 7n + 2 − ⌊n/5⌋` and `length(w) ≤ 4n` for some natural number `n`. The intervening bits are arbitrary. |
| `center_sparse_burst` | For every nonempty word `w` starting in 1, the block `0^h w` cannot repeat forever if `h ≥ Burst.separation (length w)`. This bound is explicit and very large. |
| `center_zeros_fast` | Every period of length at least `Zeros.span k` contains at least `k + 3` zeros. The first thresholds are 24, 67, 186, 510, 1385 and 3750. |
| `center_high_weight_bound` | Any fixed upper bound on the number of ones gives an explicit upper bound on the period length. |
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
