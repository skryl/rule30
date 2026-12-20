# Rigidity for the sixteen exceptional elementary rules

A label can record a bit, a colour, a short record, or a value in any
fixed alphabet. Give each disjoint block of m consecutive bits the
same labelling function. Assume m ≥ 1 and use **all binary rows**.

Suppose two rows with identical label sequences always have identical
label sequences after p ≥ 1 ticks, with the block grid shifted by any
fixed integer s. For each rule in this list the label is either
constant or injective on the m-bit words.

    30   45   75   86   89   101   106   120
    135  149  154  166  169  180   210   225

[Lean theorem and rule numbers](../../../Rule30/CoarseSixteen.lean) ·
[Exact hypothesis](../../../Rule30/CoarseAligned.lean) ·
[Original Rule 30 proof](../../../Rule30/BlockFactor.lean)

In particular, for m ≥ 2 no binary label taking both values works.
The columns of labels may undergo **any** deterministic update.
The proof needs no assumption that this update is local.

## A classification of all 256 elementary rules

For the ordinary coarse-graining question use m ≥ 2, take p = m
and s = 0, and require a nonconstant map from m-bit words to bits.
After the m ticks the new label must be a Boolean function of
the three previous labels at the block and its two neighbours.

[Coarse.answer](../../../Rule30/CoarseClassification.lean) proves
that such a projection exists **exactly for the other 240 rules**.
[Coarse.complete](../../../Rule30/CoarseClassification.lean)
proves that whenever any width works, some width at most nine
works. The size limit does not enter the impossibility proof.
This classifies source rules by existence of at least one target.
The question of all possible source-target pairs is finer.

| Source rules | Witness or obstruction |
|---:|---|
| 226 | Some word of length at most nine never appears after a single step. Test for that word. |
| 14 | The two intermediate sites cancel in two ticks. Read one bit per two-cell block. |
| 16 | Any total deterministic label is constant or injective. |

For example, read **100101001** from west to east for rules 37
and 164, or **010010010** for 91 and 218. Each word has no
one-step preimage under the indicated rules. These four rules
also survived the size-seven binary search. A width-nine label
testing equality with that word takes both values on initial rows,
then always outputs zero. The label is nonconstant, while the
induced target is rule 0. These are valid witnesses under the
published convention, which includes projections to rule 0.
They illustrate why a positive result can have little predictive
content. For a nonconstant target example, rule 90 on every
other cell after two ticks is again rule 90.

The [Lean certificates](../../../Rule30/CoarseCheck.lean) list
bits in the reverse order, east first. Lean checks each word
using the [four possible boundary pairs](../../../Rule30/CoarseForbidden.lean)
of a preimage. It checks the [alternate-site identity](../../../Rule30/CoarseBinary.lean)
on every five-bit neighbourhood. Reconstruct the words by
breadth-first search and cross-check them with independent row
enumeration using the following commands.

```sh
lake build Rule30.CoarseClassification
python3 -m research.general.block_codes.coarse
python3 -m unittest tests.python.general.test_coarse
```

## The published question

Israeli and Goldenfeld, [Phys. Rev. E 73, 026203 (2006)](https://doi.org/10.1103/PhysRevE.73.026203),
[§§III–IV](https://arxiv.org/abs/nlin/0508033), reported coarse
grainings for 240 elementary rules and listed the symmetry classes
of 30, 45, 106, 154 as exceptions. Song and Grochow,
[§§IV–V](https://arxiv.org/abs/2012.12153), searched binary
projections through size seven and explicitly asked whether the
sixteen could ever be coarse grained. Set p = m and s = 0 in
the theorem. A commuting projection gives the required preservation
of label equality and any irreversible nonconstant projection
would contradict the conclusion.

## Prior proofs and the scope of this implementation

Trevor Cappallo with Claude gave a [public Lean proof for Rule 30](https://github.com/WolframInstitute/Rule30PrizeKit/pull/614)
on 7 December 2026. It handles every width N, every label set,
N ticks and the ordinary fixed grid. The announcement also reports
a paper proof for the fifteen related sources. The repository here
contains a separate implementation covering all sixteen in Lean,
together with the 240 positive cases. No priority claim is intended
for the sixteen-rule classification.

One can also recover the arbitrary clock and moving grid statement
from the usual all-width, all-label theorem. Iterate the label
compatibility m times. The displacement ms is a whole number of
m-bit blocks, so equality of the output labels holds on the original
grid as well. Group p successive blocks into a new block of width
mp, labelled by the tuple of p old labels. After mp ticks this
tuple labelling respects the usual supercell rule by locality.
A nonconstant, noninjective label would give such a tuple labelling.
The direct proof below does not need this reduction.

This concerns total projections on the full shift. An encoding of
valid words with prescribed neighbours can have collisions on
invalid words. A simulation required only on such an encoding,
overlapping observations, or approximate or probabilistic
compression are outside the hypothesis. In particular this gives
no obstruction to Turing universality in general.

## Proof in six steps

1. **Align the observation.** Read a block from east to west.
   In a frame moving right at speed one, the update on the block
   depends only on its previous bits and two cells to the east.
   Iterating the proposed label update m times aligns its grid
   with that moving frame, regardless of s. A collision within
   one block must survive each such interval for every common
   exterior. [Physical coordinates](../../../Rule30/CoarsePhysical.lean)
   and [alignment](../../../Rule30/CoarseAligned.lean).

2. **Reduce to one exceptional truth-table entry.** Up to reflection
   the local rule has the form
   `left XOR c XOR ((center = u) AND (right = v))`.
   Each two-cell boundary value gives a triangular permutation
   of the block. Every finite-prefix permutation has order
   dividing a power of two. Preservation of equality over a full
   interval thus holds in both directions. [Eight left-permutive
   rules](../../../Rule30/CoarseRule.lean) and
   [reflection](../../../Rule30/CoarseMirror.lean).

3. **Remove one tick at a time.** At any chosen time t there is
   some physical exterior history whose next observation can
   realize each of the three possible actions without altering the
   history through t−1. To see this, set two adjacent diagonals to
   the active value u. In the moving frame, each position toggles
   its own future value while leaving everything farther east
   alone. This allows the diagonals to be prescribed from east to
   west. Flip one of two fresh bits at distance 2t or 2t+1 to
   choose the action. Cancel the common prefix by surjectivity,
   working back from the last tick. The relation obtained by
   pulling back label equality through k ticks is independent of
   which next action we choose. This is a statement about
   relations. Arbitrary histories need never occur in an actual
   evolution. [Diagonal](../../../Rule30/CoarseDiagonal.lean),
   [fork](../../../Rule30/CoarseFork.lean) and
   [suffix induction](../../../Rule30/CoarseSuffix.lean).

4. **Generate bit flips.** At each suffix length, exchanging
   two one-tick choices gives a flip of bit zero and a controlled
   flip of bit one. Conjugating a flip of bit i through a tick
   affects at most i, i+1, i+2. The effect at i+2 depends on
   the preceding bit with a nonzero Boolean derivative. Comparing
   the conjugate with a flip of i+1 isolates a flip of i+2.
   Induct over i, retaining all suffix lengths. [First two
   operations](../../../Rule30/CoarseFirst.lean),
   [conjugacy](../../../Rule30/CoarseConjugate.lean) and
   [induction](../../../Rule30/CoarseChain.lean).

5. **Propagate a collision.** Label equality is now invariant
   under every translation by a bit mask. If two equally labelled
   blocks first differ at i, the preceding derivative changes
   their difference mask at i+1 alone. Translating and comparing
   the two pairs shows the label ignores bit i+1 everywhere.
   Iterating makes it ignore the westernmost bit. A collision
   differing only in that last bit gives the same conclusion
   directly. [Kernel](../../../Rule30/CoarseKernel.lean) and
   [edge cases](../../../Rule30/CoarseCollapse.lean).

6. **Cross one boundary.** Flip the westernmost bit of the
   neighbouring block to the east. The initial labels do not
   change. After any prescribed positive duration, some choice
   of exterior makes this flip visible at bit zero of the target
   block. A fresh far-eastern bit can change the final contribution
   without changing earlier ones, so exact cancellation cannot
   hold for every background. This gives a collision differing
   at bit zero, and step 5 forces the label to be constant.
   [Visibility](../../../Rule30/CoarseVisible.lean),
   [neighbour](../../../Rule30/CoarseStability.lean) and
   [conclusion](../../../Rule30/CoarseRigidity.lean).

## Verify

Run `lake build Rule30.CoarseSixteen` with the pinned toolchain.
The theorem `Rule30.Coarse.dichotomy` quantifies over arbitrary
widths, time scales, shifts and label types. Lean identifies
each Wolfram number by checking all eight neighbourhoods.
The original Rule 30 proof remains available independently.
