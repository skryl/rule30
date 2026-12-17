# Exactly which actions can a controlled strip perform?

[The classification theorem](../../../Rule30/TransitClassification.lean) gives a necessary and sufficient test, together with a compiler, for the full table of a finite controlled strip. The test also determines the exact number of actions, the possible time residues and how much scratch space is needed for arbitrary Boolean outputs. It leaves open whether an autonomous exterior can supply every such action.

Number strip cells 0, 1, … starting at the supplied boundary. Each tick takes two external bits a,b and updates all cells together.

    new[0] = x[0] XOR (a OR b)
    new[1] = x[1] XOR (x[0] OR a)
    new[j] = x[j] XOR (x[j−1] OR x[j−2])            for j ≥ 2

The effective alphabet has three letters since 10 and 11 give the same update. A word of letters acts on every possible initial strip value. Two words give the same action if all outputs agree for all inputs.

## The test

At width m each output j must be x[j] XOR a function of the previous j bits. Call this property unitriangularity. Let Dᵢ f denote the XOR of f before and after flipping input i. For any proposed output table F, apply the following additional test for some integer L.

For every i and positive r with j = i + 2r < m, differentiate output j in the r+1 inputs

    i, i+1, i+3, …, j−1.

The result must be constant in all other inputs and equal to the binomial coefficient binom(L,r) modulo two.

These tests are exact. If they hold, [realize](../../../Rule30/TransitClassification.lean) constructs a word implementing F and having length congruent to L modulo 2ᵐ. A word of length L always passes the tests. The compiler gives no guarantee that the shortest word has length L.

## Why the final table records time

For each r, XOR the complemented output at i+2r over all assignments to the r intermediate inputs i+1, i+3, …, i+2r−1. Write this bit as Rᵣ(t) after t letters. Then

    Rᵣ₊₁(t+1) = Rᵣ₊₁(t) XOR Rᵣ(t).

To see why, pair two initial assignments differing at i+2r+1. They continue to agree at all earlier cells, and their bits at i+2r+1 remain opposite. When the two OR terms entering the next cell are XORed, that intermediate bit disappears and the complement of the earlier cell remains. [TransitIntegrals.lean](../../../Rule30/TransitIntegrals.lean) proves this cancellation for arbitrary boundary signals.

Now XOR two such observations with opposite initial values at i. At order zero the result is always one. Higher orders start at zero and obey the displayed addition rule, producing Pascal's triangle modulo two. In particular r = 2ʰ reads bit h of the elapsed time. [TransitTimeBits.lean](../../../Rule30/TransitTimeBits.lean) proves this using binary finite differences.

There is also an exact history result. At known length n the full table on 2n cells determines every effective letter. A difference in the first letter appears in the order n−1 observations at i = 0 or 1, unaffected by later letters. Remove that first action by invertibility and repeat. Comparing any two lengths at most n requires at most 2n+1 cells. Thus distinct effective words always give distinct actions on sufficiently long strips. See [TransitFaithful.lean](../../../Rule30/TransitFaithful.lean).

## Why the tests suffice

Call a Boolean toggle admissible at j if it depends only on earlier inputs and all the specified higher differences vanish. The toggles at 0 and 1 are unrestricted apart from the dependence condition. At n+2 every admissible toggle has exactly the form

    b(x[0],…,x[n]) XOR (x[n+1] AND c(x[0],…,x[n−1])),

where b is arbitrary and c is admissible at n. The derivative in x[n+1] is precisely c. This class is stable under substitution by a unitriangular map.

[TransitFullGate.lean](../../../Rule30/TransitFullGate.lean) implements every admissible toggle, restoring all other bits. At each width m these programs take a multiple of 2ᵐ ticks.

* Conjugate a toggle at n by one update with boundary 00. Cancel the two earlier changes using already compiled gates. The remaining change at n+2 is c AND the complement of the previous value at n+1.
* Toggle n+1 by an admissible function g, and run the transported and earlier gates twice in alternation. The new target now changes by c AND g.
* Every function b on n+1 inputs is a sum of such products. [TransitSpan.lean](../../../Rule30/TransitSpan.lean) proves this by peeling off the last input and exchanging the two factors.
* Adjust the lower terms of the transported gate by an arbitrary b. This gives the stated admissible form.

For the complete compiler, start with L ticks at boundary 00. Repair outputs one at a time in increasing order. Since the current and desired tables have the same prescribed differences, their discrepancy at the current cell is admissible. Compose that discrepancy with the inverse of the current action to express it on the live input. Its program preserves the time residue, so the next discrepancy is again admissible.

## Sharp scratch and clock bounds

[The one-scratch compiler](../../../Rule30/TransitFullGate.lean) toggles target n+1 by any function of the first n bits. The intervening bit n can start either way and is restored. For three or more inputs this extra cell is necessary in the worst case. Without it, the AND of the last three inputs violates the first difference test even if all earlier outputs may change. See [TransitScratch.lean](../../../Rule30/TransitScratch.lean).

For a width m define h as floor(log₂(m−1)), taking h = 0 when m ≤ 1. Every action has one length residue modulo 2ʰ. [TransitExactClock.lean](../../../Rule30/TransitExactClock.lean) proves that **every sufficiently large length in that residue works**. The higher Pascal entries in the test see only those h bits. Choose a representative program for each permitted residue modulo 2ᵐ and append whole return cycles.

If [prefix transitivity](../../general/transitivity/README.md) holds, these congruences are also sufficient for a common readout tick on any finite list of independent physical strips. Each strip can have specified starting and ending exterior prefixes. [TransitSynchrony.lean](../../../Rule30/TransitSynchrony.lean) chooses a larger test width to enforce the required time bits and uses finite recurrence to preserve the earlier readouts. This conditional result allows different exteriors on different strips.

## Exact count

At a single cell j the number of independent code bits for an admissible toggle is d(j), where

    d(0) = 1,   d(1) = 2,   d(j+2) = 2^(j+1) + d(j).

The h clock bits and these independent choices give **exactly 2ᴺ actions**, with

    N = h + d(0) + ⋯ + d(m−1)
      = h + (2^(m+1) − 2 + m + floor(m/2)) / 3.

[TransitActionCodes.lean](../../../Rule30/TransitActionCodes.lean) constructs a bijective enumeration. [TransitExactCost.lean](../../../Rule30/TransitExactCost.lean) derives the formula and combines it with [the period bound](../cost/README.md). An exterior of support l covering all width-m actions on one orbit must satisfy

    2N ≤ l + m + floor(log₂(l+m)) + 2.

At m = 13 the exact count is 2⁵⁴⁷⁰. The sharper interval bound requires at least **10,921 exterior cells** for one orbit covering every action. This bound concerns the entire catalogue. It does not imply a comparable cost for an individual action.

## Replay

[transit_actions.py](transit_actions.py) provides a table classifier, index conversion in both directions, and effective-word recovery at known length. Running it prints the action counts in bits and clock moduli through width 13.

    python3 -m research transit_actions
    python3 -m unittest discover -s tests -p test_transit_actions.py

The tests compare the complete reachable groups through width four, check random table round trips through width nine, recover all effective words through length four, and verify the three-input scratch example. The constructive Lean compiler can produce long programs. The Python index routines operate directly on the finite tables.

[Counting across all exteriors](../entropy/README.md) uses this classification to prove that failure of physical coverage would leave only a doubly exponentially small fraction of all tables accessible, even when every finite exterior and every time are pooled.
