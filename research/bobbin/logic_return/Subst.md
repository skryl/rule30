# Age-dependent dispatch and binary substitutions

A single binary slot selects one of two arbitrary continuations and
rewrites a separate binary register in 52 source sweeps. Both branches
return to the same cursor in the original data format. We also have a
decoder for a nested pair of equal-population words, and a necessary
condition on every exact two-symbol substitution decoder.

These results concern the original five-appendant cyclic-tag source.
The dispatcher consumes its bank. Regenerating the program indefinitely
and obtaining an intrinsic Rule 30 alarm remain open.

## Dispatch from a growing register

Choose any two finite words of high positions modulo five. The compiler
writes a common bank over just 0 and 1. At cursor four the bank goes
through the following entering phases, where k counts completed triples
of sweeps at phase four.

```text
4^(3k+1) 3 3 0 4 1 1 0
```

Every triple turns a 0 into 10 and keeps a 1 unchanged. After the
last phase four and two phase threes, every original 0 has become
`3^(k+1) 0` and every 1 has become `3`. The next sweep, at phase zero,
emits one symbol per original zero. Number those zeros from one. At
zero j the emission is

```text
(j × (k + 1) + number of earlier ones) mod 5
```

[The weighted scan](../../../Rule30/BobbinLogicReturnSubstRamp.lean)
proves this calculation and the exit phase for arbitrary input.
[Periodicity](../../../Rule30/BobbinLogicReturnSubstRampClock.lean)
lets us check each age class at just one representative.

[Ten packet certificates](../../../Rule30/BobbinLogicReturnSubstRampSelect.lean)
cover two choices and five output symbols. A packet contains a digit
sequence y specifying what the scan should emit at age zero. For each
digit d, put enough ones before the next zero to make the running scan
equal d. Add trailing ones to restore cursor zero. At age one the same
sequence has become y with j added to digit j modulo five. The common
last four phases, `4110`, emit the desired digit from one sequence
and erase the other. Every packet restores all of its entering phases,
so concatenation builds the two independent output words.

[Ramp.fire](../../../Rule30/BobbinLogicReturnSubstRampFire.lean) proves
the result for every k congruent to zero or one modulo five. The two
programs `3021` and `434`, for example, share a bank with 1,510 highs.

| Age k | Sweeps | Output |
|---:|---:|:---|
| 0 | 8 | 3021 |
| 1 | 11 | 434 |
| 5 | 23 | 3021 |
| 6 | 26 | 434 |

[Resonance.Launch](../../../Rule30/BobbinLogicTailResonanceLaunch.lean)
supplies the two short phase sequences on the actual source orbit.
One optional high after the bank selects age zero or one. The common
trigger vanishes and the selected output becomes the entire queue at
cursor zero. The higher ages above illustrate the bank under prescribed
histories. Only the short phases are needed for this trigger.

## Rewriting an independent word

The selector can also act on an arbitrary binary word stored between the
bank and the final timing packet. Write each data zero as a high at
residue 2 and each one at residue 1. Neither the bank nor the timer
depends on the data or their length. One [short version](../../../Rule30/BobbinLogicReturnSubstRampData.lean)
emits `243` and `2` for the two letters on the first branch, or `42` and
`4` on the second. In each code, the final residue identifies the letter.
[Lean verifies](../../../Rule30/BobbinLogicReturnSubstRampCode.lean)
that no two words collide.

The [synchronized version](../../../Rule30/BobbinLogicReturnSubstRampStep.lean)
uses a different timer. The selected continuation contains a final
phase sequence for the data. This returns them to the original format
and leaves the user-supplied command directly ahead of them at cursor 0.

| Selector | Sweeps to selection | Intermediate residues for 0, 1 | Further sweeps | New data for 0, 1 |
|---|---:|---|---:|---|
| 0 | 8 | `4024`, `40` | 44 | `001`, `0` |
| 1 | 11 | `240`, `2` | 41 | `01`, `0` |

The two substitutions remember their order. With x zeros and y ones,
selector 0 gives counts (2x+y, x) and selector 1 gives (x+y, x).
Starting with `001`, the first count always exceeds the second and both
are positive. The quotient of the new counts therefore gives 2 or 1
according to the most recent selector, and the remainder gives the
previous second count. [The history theorem](../../../Rule30/BobbinLogicReturnSubstRampHistory.lean)
proves that even the final pair of counts distinguishes every finite
directive list. This counting argument proves injectivity. Decoding
the counts by division is a separate calculation outside the source.

A finite sequence of further updates can be included in the initial
command. Each costs 52 more source sweeps. The first selection reads
a single literal slot. The additional updates follow the supplied
sequence. No claim of indefinite self-issued updates follows.

[The simulator](bobbin_logic_return_subst_step.py) shares repeated
binary strings to avoid expanding a large installation. For data
`001` and continuations `032` and `43`, the two 57,776,499-bit inputs
differ in exactly one position. The first gives `0010010` after
306,966,329 commands, the second `01010` after 555,079,635 commands.
The sweep count is identical. The number of bits processed per sweep
depends on the evolving queue.

## Which binary substitutions can be reversed?

Encode two letters by words A and B with AB different from BA. Replace
the first letter by a binary word u, and the second by v. For example
a simultaneous substitution could send A to AB and B to B. A decoder
must use one fixed entering phase history to recover **every** original
finite word exactly. The final cursor history can vary with the input.
No restriction is placed on the lengths of A and B.

When the combined length of u and v exceeds two, the
[determinant theorem](../../../Rule30/BobbinLogicReturnSubstExact.lean)
requires the following integer to be divisible by five.

```text
(count A in u × count B in v) − (count B in u × count A in v)
```

The counts refer to abstract letters before replacing them by blocks.
This restriction applies even when the forward substitution is provided
externally. Here is the argument for a determinant prime to five.

1. [One sweep at a time](../../../Rule30/BobbinLogicReturnSubst.lean),
   a block shifts the next cursor by an amount depending only on earlier
   cursors. The last cursor therefore acts by addition modulo five.
2. [Path sums](../../../Rule30/BobbinLogicReturnSubstFlow.lean) along u
   and v determine each letter's contribution modulo five. With no
   hidden phases this is the invertible two-by-two count matrix. Each
   extra cursor is eliminated by taking finite differences along its
   five possible values. The [fifth difference](../../../Rule30/BobbinLogicReturnSubstRigid.lean)
   vanishes modulo five. [Dividing out the equal residues](../../../Rule30/BobbinLogicReturnSubstWeight.lean)
   repeatedly lifts this rigidity to natural-number lengths.
3. [Reachable histories](../../../Rule30/BobbinLogicReturnSubstReach.lean)
   after complete blocks are closed under each letter individually.
   Compare any two such histories. The two complete block outputs agree,
   so the individual letter lengths must agree as well. Cutting the
   common outputs at those lengths shows that
   [each letter's output is fixed](../../../Rule30/BobbinLogicReturnSubstUniform.lean)
   throughout the reachable histories.
4. Let C and D be those two outputs. Then A and B are u and v built
   from C and D. The new blocks are still noncommuting and their
   combined length is strictly shorter. The same decoder also works
   on this shorter pair. [Strict descent](../../../Rule30/BobbinLogicReturnSubstDescent.lean)
   gives the contradiction.

[The Ribbon corollary](../../../Rule30/BobbinLogicReturnSubstRibbonExact.lean)
is an exact criterion for the existing Swap, Add and Mix instructions.
On the literal 0 and 2 alphabet, a fixed decoder on every finite word
exists exactly when the sequence consists only of swaps. Extra markers,
different histories selected during the computation and restricted input
languages fall outside this criterion.

## A substitution that does decode

The words `022` and `220` have the same counts and different order. The
determinant is zero. The phase history `04444444332` sends the first
word to `0` and the second to `2`, preserving the entering phases.
[Balanced decoding](../../../Rule30/BobbinLogicReturnSubstBalanced.lean)
proves this for arbitrary concatenations and any number of nested layers.
The depth-n encoding of a length-m word has length m × 3^n. Repeating
the eleven phases n times decodes it. A [22-sweep writer](Balance.md) now builds this code from one
mark per bit and a shared spacer design. A single raw bit can select
between recovery and complement. These spacers still need a way to
regenerate themselves.

```sh
lake build Rule30.BobbinLogicReturnSubstRibbonExact Rule30.BobbinLogicReturnSubstBalanced Rule30.BobbinLogicReturnSubstRampHistory
python -m research.bobbin.logic_return.bobbin_logic_return_subst 3021 434
python -m research.bobbin.logic_return.bobbin_logic_return_subst_step 001 032 43
python -m unittest tests.python.bobbin.test_bobbin_logic_return_subst tests.python.bobbin.test_bobbin_logic_return_subst_step
```
