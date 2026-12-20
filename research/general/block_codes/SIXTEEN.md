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
