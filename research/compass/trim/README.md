# Logarithmic pass count and a nonregular mark language

The uniform [three-entry decision theorem](../triad/README.md) admits a much smaller cutoff. Let n be the number of ones on the initial binary tape and take the integer logarithm of zero to be zero. **For every three-entry table and every designated phase**, if a mark ever occurs, the index of its first generation is at most

```
max(12, 2 floor(log₂ n) + 6).
```

The first generation has index zero. If both unmarked entries have at least one one in their appendants, the bound is 12 for every input size. A generation covers the entire tape present at its start. A bound on the number of generations leaves their lengths unrestricted.

The logarithmic order is necessary. The fixed table `("0", "100", "")`, with phase 2 marked, has inputs of length `15 × 4^d` whose first marks occur at generation d+1. Its mark language is nonregular. This last assertion concerns deterministic one-pass recognition on the original binary input. These results do not impose a bound on the states of a physical observer taking measurements from a Rule 30 orbit.

## The shorter cutoff

Use the same ordered colors of ones and ending phase as [Triad](../triad/README.md). For a color b, write d(b) for the appendant length modulo three. Only cases using a growing bound in the first proof need improvement.

### Color a deletes, b has a monochrome rule

* If d(b) is zero, runs of b remain monochrome, and a-runs vanish. Writing R for the number of runs, the next value obeys `2R' ≤ R+1`. If the first mark is still at least two generations away, the word must contain both colors. Backwards induction gives `R ≥ 2^j+1` when the first mark is j+2 generations away. [Tax](../../../Rule30/CompassTrimTax.lean) proves the inequality including endpoint corrections.
* If d(b) is nonzero and each b emits two identical colors, every generation after the first is a concatenation of equal pairs. Collapse each pair to one symbol. The new increments are doubled. If r is the original single child residue, the new b residues are `r, d(b)+r`. They differ, so the repeated-word bound for a mixed production applies. The first mark is at most 4. See [Blocks](../../../Rule30/CompassTrimBlocks.lean).
* With a nonzero d(b) and one child, a silent successor requires that no three b's occur consecutively. For token counts N and N' this gives `3N' ≤ 2N+2`. When the first mark is at least three generations away, one of the next two transitions deletes a symbol. Hence a mark is at most 2N generations away. Combining the two estimates, if the first mark is at least 2j+5 generations away then `N ≥ 2^j+2`. See [Dilute](../../../Rule30/CompassTrimDilute.lean).

### Both colors emit single children

When both increments equal d and the length stays L, each token's position remains fixed. Its incoming phase increases by Ld on each pass. The incoming phase and current color evolve independently on nine states. Any first hit occurs before generation 9. See [Uniform](../../../Rule30/CompassTrimUniform.lean).

For unequal nonzero increments consider just two consecutive tokens, their children and their grandchildren. If all are silent, the pair of incoming phases for parents and children determines the first token. [Opposite](../../../Rule30/CompassTrimOpposite.lean) checks all 162 combinations of increments, child residues and incoming phases. Ninety combinations admit no first token, 72 admit one, and none admits both.

For a first mark at least four generations away, the lookahead is available even at the last position of the tape, using the next generation. Thus two such states of equal length with identical phase pairs have identical token lists. The nine phase pairs cannot repeat before a first hit, except inside the final three generations where this reconstruction no longer applies. This gives the bound 12.

[Bound](../../../Rule30/CompassTrimBound.lean) combines these estimates with the remaining constant cases. In `Rule30.Rotor.Front.Pair.Compass.Trim`, `quick` proves the executable test equivalent to source reachability, `allTables` gives the pass cutoff and `productive` proves the constant bound.

## Why a fixed example defeats every input DFA

For the table `("0", "100", "")`, color zero deletes and advances the phase by one. Color one emits the current phase and leaves it unchanged. Define two encodings of a color word by concatenating these blocks.

| Color | Lift into four colors | Encode into three input bits |
|---|---|---|
| 0 | 1000 | 100 |
| 1 | 0100 | 010 |
| 2 | 0010 | 001 |

Write S for the lift and E for the binary encoder. Every lifted block contains one 1 and three 0s. Its zero count resets the ending phase. Starting at phase p, processing S(w) produces w with p added to each color. The encoded binary tape E(w) has ending phase zero and precisely the color list w. [Lift](../../../Rule30/CompassTrimLift.lean) proves both identities.

Set `L(n) = E(Sⁿ(0))` and `R(m) = E(Sᵐ(1))`. The concatenated input `L(n) R(m)` has length `3(4ⁿ+4ᵐ)`. Every pass while both levels are positive removes one level from both.

* When n=m the remaining colors are 01 at phase zero. This leads to a single 1 at phase one, which stays fixed and silent.
* When n<m the left zero deletes and shifts the phase by one before the remaining lifted right block. Lowering the block then turns at least one 1 into a 2. The first mark is at generation n+1.

For every n<m the same suffix R(m) thus distinguishes prefixes L(n) and L(m). In [Separate](../../../Rule30/CompassTrimSeparate.lean), `nonregular` constructs an injection of the natural numbers into any correct deterministic one-pass state type, and `noAutomaton` excludes every finite size. Taking m=n+1 gives the logarithmic lower bound.

## Verification

```sh
lake build Rule30.CompassTrimSeparate
python3 -m unittest discover -s tests -p test_compass_trim.py
python3 -m research compass_trim 6 7
python3 -m research compass_trim 6 6
```

The [replay](compass_trim.py) runs the literal binary source, then checks it against a compressed generation calculation. For levels 6 and 7 the tape has 61,440 bits, and the first mark occurs at pass 7. At equal levels 6 and 6 no mark occurs. The infinite statements use the Lean proofs.
