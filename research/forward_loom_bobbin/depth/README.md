# Bobbin has a nonregular input exhaustion language

Two independent inputs can be compared for equality by waiting
for the unmodified five-rule tag system to empty. The input family
uses a fixed substitution. All tests for unequal inputs have
permanently nonempty queues. The theorem holds even if every input
is made of X and Y records with just one trailing zero.

## Two depth words

Use the [one-position FIFO](../fifo/README.md). Starting
at write position q = 0, use digits 0 and 3 and the substitution

    H(0) = 0
    H(3) = 333033
    U(n) = H^n(3333).

In ordinary binary tapes, write 0 as P = 10000 and 3 as B = 00010.
The two operands i and j contribute U(2i) and U(2j), concatenated
without a separator. **The queue empties iff i = j.**

There is also an X/Y encoding. Use X = 01000 and Y = 00100. Write
each 0 as XXXYXX and each 3 as XYXXXX. Append XXXX and one zero
once, at the end of the whole input. Two sweeps produce exactly
the same FIFO as the P/B version. Each six-record code advances
the prefix count by five and restores the write position. Its
one Y writes the requested residue. Only the fixed tail changes
the final write position to zero.

## Why it works

At q = 0, the three leading 3s of H(3) advance the write position
to 3. Its 0 writes a 3, then the two remaining 3s restore q to
zero. H(0) simply writes a 0. Each full generation removes exactly
one level of H from both operands while both have positive depth.

If they reach depth zero together, all eight remaining high
positions are 3 and write no further highs. The final zeros drain.
When only the left has reached zero, its four 3s shift q to 4.
The remaining right operand decodes at this phase to a nonempty
word of 2s and 4s. When only the right has reached zero, the left
decodes one more time before the shift. Since the initial depths
were even, the left still has a positive depth on its next pass.
It too decodes to 2s and 4s at q = 4. At this phase, any nonempty
word without 3 stays nonempty without 3 forever.

Without doubling, exhaustion on U(i) U(j) holds **exactly** when
i = j or i = j+1. The latter case explains the extra factor of
two in the equality test.

[Depth](../../../Rule30/ForwardLoomBobbinDepth.lean) checks every branch and
the permanent survival invariant. [Compare](../../../Rule30/ForwardLoomBobbinCompare.lean)
proves the complete two-depth law and both equality tests.
[Nonregular](../../../Rule30/ForwardLoomBobbinNonregular.lean) shows that
a deterministic reader deciding exhaustion would have to reach
pairwise distinct states on all the left operands. The matching
right operand distinguishes any two. It proves the impossibility
for every finite state count, for both binary tapes and X/Y choices.

The representation uses 5^(n+1)−1 digits for U(n). This test does
not claim efficient comparison of compressed integers. It proves
nonregularity for the fixed source's **input** language, with no
claim of undecidability, universality or a Rule 30 installation
for all these tapes.

## Replay

    python -m research forward_loom_bobbin_depth 2 2
    python -m research forward_loom_bobbin_depth 2 0
    python -m research forward_loom_bobbin_depth 2 1 --blocks
    python -m unittest discover -s tests -p test_forward_loom_bobbin_depth.py

The two arguments are the actual substitution depths, before any
optional doubling by the caller. The first X/Y example empties at
command 17933. The second reaches permanent survival by command 9229.
The P/B example exhibits the adjacent-depth case.
