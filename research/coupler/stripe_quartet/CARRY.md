# Information in the written bit

The [four recurring instructions](README.md) act on a single target
`R` eight sites after a clock tap. Their output alone retains an entire
input register. It can also select different operations on the next
site even when the two executions previously held the same answer.

Site numbers below are moving coordinates. Site `j` at tick `t` is
ordinary Rule 30 cell `j−t`. The rows evolve continuously from tick zero.

## What changes at a split

At sites `k+6..k+9` write the four current bits as `u v R M`.
Two of the simultaneous Rule 30 updates are

```text
R' = u XOR (v OR R)
M' = v XOR (R OR M).
```

A split compares two executions or two dates at which the old targets
agree. The commands differ and produce opposite new targets. One tick
later `R'=1` selects a constant function on the previous memory, while
`R'=0` selects identity or negation. The actual memory values then
evolve by those functions. The two resulting memories can coincide.

## Which inputs can be distinguished

Use the [loaded registers](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md) with a chosen
rank `n`. The loaded word has `n` lower bits and one high result,
which can come from comparing two counts. The tap has half-period
`P = 4 × 2^n`.

* Given any two distinct words, compare the target traces at the same
  relative dates after their loads. After a sufficient setup delay
  `8(2P+20)`, every window of `2P` consecutive ticks contains a split
  and a merge. A merge means unequal old targets and equal new ones.
* A single target trace of length `2P` therefore identifies all `n+1`
  bits. Even the list of `2P` changes, each the XOR of consecutive target
  values, suffices. This needs a common relative start and a known rank.
* When only the high input changes, every 24 consecutive ticks starting
  at or after the common load contain both transitions. This bound is
  independent of rank and requires no setup delay.

For example, at rank one, sample both input bits on one period at
the setup delay.

| Lower bit and high result | Raw target | Consecutive changes |
|---|---|---|
| 00 | 0100111000001100 | 1101001000010100 |
| 01 | 0000110001001110 | 0001010011010010 |
| 10 | 1100010011100000 | 0100110100100001 |
| 11 | 1110000011000100 | 0010000101001101 |

## A second physical target

Start at rank zero and change a single initial site of the deep input.
The first tap is at 30 and its target at 38. The existing register
restart theorem supplies a second installation at rank one on the
same execution by 1,641 ticks past the original load. Its lower bit
still differs, regardless of the two new high results. Thus every
16 ticks starting at least 1,929 ticks after the original load
contain a split at 126. Its output chooses the operation at 127.
The same conclusion applies to opposite comparisons loaded at the
same time.

| Two executions | Initial load | Sampled splits at 38 | Sampled splits at 126 |
|---|---:|---|---|
| One changed input site | 105 | 107, 113, 115 | 2036, 2040, 2042 |
| Compare 2 ≤ 1 and 1 ≤ 2 | 2331 | 2333, 2338, 2342 | 4260, 4264, 4268 |

These are sampled dates. The setup bounds need not give the earliest
physical response.

## One execution

For any fixed displacement that separates two settled lower target
values, compare dates that far apart on each higher controller of the
same execution. Every settled period has a split at the higher target.
For example, taking the displacement to be the half-period of rank
`m` gives splits at every rank from `m` onward. There are arbitrarily
distant controllers and arbitrarily late splits.

This last statement compares two times on the same orbit. Its proof
uses period divisibility. Other cells can also differ between those
times. The two-execution result above establishes dependence on a
single initial site for the first two ranks.

## Proof and replay

[CarryResult](../../../Rule30/CouplerStripeQuartetCarryResult.lean)
imports the proofs, all in `Rule30.WriteChain.Quartet`.

1. For two opposite incoming streams, consider the five intervening
   sites `k+3..k+7` and the target on each side. A finite rank on 4,096
   state pairs strictly decreases whenever the target XOR remains
   constant. Lean checks both input choices at each state. This bounds
   runs of agreement by nine and disagreement by thirteen from the
   first tick after load. Theorem `short` gives both transitions.
2. If a shift preserves the late target up to a fixed complement, any
   multiple of the shift has the same property with some fixed sign.
   Unless the shift is divisible by `2P`, one multiple gives opposite
   incoming streams. The bounded runs rule this out. Theorems
   `Source.full` and `Source.targetPeriod` give the exact period.
3. The physical load aligns each word to a reference phase. Distinct
   words force distinct phases modulo `2P`. Synchronization of the
   moving strip and the preceding argument give `separateInputs`,
   `identify` and `identifyDelta`. Theorems `recurrent` and `fromPin`
   lift this to the second rank. Theorems `handoff` and `eachRank`
   compare dates on one orbit.

Run these commands from the repository root.

```sh
lake build Rule30.CouplerStripeQuartetCarryResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_quartet_carry
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet_carry compare
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet_carry word
```

The [replay](coupler_stripe_quartet_carry.py) also accepts `pin` and
`single`. It samples the four literal sites on unmodified trajectories.
The [rank generator](coupler_stripe_quartet_carry_table.py) supplies
candidate bounds, which Lean verifies independently.

Each fixed controller remains ultimately periodic. Distinguishability
by a readout does not implement an autonomous decoder, a compiler for
arbitrary programs or a halt detector.
