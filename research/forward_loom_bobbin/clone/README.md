# How soon can a five-rule queue copy its own control?

For the original five Bobbin appendants, a nonempty block cannot
preserve its boundary phases and emit two or more exact copies of
itself in at most four sweeps. [Clone.multiple](../../../Rule30/ForwardLoomBobbinCloneResult.lean)
covers every block length, every integer factor ≥ 2 and every phase
history of that duration. The interior of the block may change the
cursor arbitrarily often.

A stronger statement concerns any word that grows by appending a
suffix. Use the [exact FIFO of high positions](../fifo/README.md).
Fix a list **s** of up to four entering phases. For a residue word
**w**, let **F**ₛ(**w**) be the descendants after those sweeps and
**A**ₛ(**w**) the list of exit phases. Reuse the same entering phases
in each generation. Suppose

    w₀ = w
    w₁ = Fₛ(w) = w ++ y
    wₙ₊₁ = Fₛ(wₙ)

Then every generation extends its predecessor. From generation 58
onward the exit phases are constant, and each new increment follows
one fixed letter substitution. Each letter in the increment separately
preserves the phases at that boundary. No later increment contains a
shifting three at generation boundaries.
[Clone.tail](../../../Rule30/ForwardLoomBobbinCloneTail.lean) proves these
claims with an explicit closed alphabet and a weight certificate.

The constant 58 is sharp for fixed **external** histories.
[Clone.sharp](../../../Rule30/ForwardLoomBobbinCloneTail.lean) starts with
the single residue 0 under 4423. The 57th increment is a lone 3.
Its processing changes the exit phases from 0030 to 1030.

## When does the original FIFO follow that history?

Start the FIFO at phase **p**. For each n from 0 through 58, put
**p** in front of the exit phases of **w**ₙ. Check that this gives
**s** followed by **p**. The test includes the intermediate phases.

[Clone.criterion and Clone.real](../../../Rule30/ForwardLoomBobbinCloneClosure.lean)
prove that these 59 checks suffice for perpetual closure. In that case
the actual FIFO after n times the length of **s** sweeps is exactly
(**p**, **w**ₙ). The sharpness example uses external phases and fails
autonomous closure.

These results concern prefix extensions and short repeating histories.
They allow growth by recoding, changing histories and longer routes.
For example, [Scale](../scale/README.md) uses 22 sweeps
for its unary doubling operation. General five-rule universality and
physical Rule 30 alarm construction remain open.

## Why finitely many tests cover all words

Write **q**ₙ for the phases leaving **w**ₙ and **y**ₙ for the increment
from **w**ₙ to **w**ₙ₊₁. The next pair is obtained by applying the
same FIFO operation to the increment alone, entering at **q**ₙ.

    (qₙ₊₁, yₙ₊₁) = (A_qₙ(yₙ), F_qₙ(yₙ))

The [auxiliary queue](../../../Rule30/ForwardLoomBobbinClone.lean) consumes
one residue at a time, appending all of its descendants. Consuming
the current contents once implements this full generation. Advancing
one letter before a generation is equivalent to advancing all its
children afterward. [Clone.carry](../../../Rule30/ForwardLoomBobbinCloneAdvance.lean)
therefore transports a bound in full generations through any number
of single-letter steps.

To find the last crossing, remove the final letter r from the input.
If the preceding output already includes r, the new increment is
one single-letter advance of the preceding increment. Otherwise
the descendants of r must contain r itself, and the suffix after
that occurrence is the entire new increment.
[Clone.surplus](../../../Rule30/ForwardLoomBobbinCloneSound.lean) formalizes
this induction. Only a single letter, its entering phases and a
position in its descendants need be tested.

| Sweeps | Nonempty crossing suffixes | Drained | Terminal phase lists with live letters | Latest settled generation |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 3 |
| 2 | 8 | 6 | 2 | 5 |
| 3 | 50 | 38 | 6 | 34 |
| 4 | 288 | 254 | 22 | 58 |

[The kernel check](../../../Rule30/ForwardLoomBobbinCloneTests.lean) verifies
all entering phase lists, including the empty list.
[The proposed weights](../../../Rule30/ForwardLoomBobbinCloneCheck.lean) are
checked on each enabled letter using the original FIFO. The output
weight always lies strictly below twice the input, or consistently
strictly between twice and three times the input. This latter case
occurs at 3434 and 4343. An integer multiplier would repeatedly
reach a whole-copy boundary in the auxiliary queue. After settlement
the [weight inequality](../../../Rule30/ForwardLoomBobbinCloneMeter.lean)
excludes every such factor.

## Replay

[The independent replay](forward_loom_bobbin_clone.py) computes
closed alphabets by removing invalid letters and searches for
positive integer weights from 1 through 5. It also tests closure of a
given prefix-extending word, stopping as soon as the suffix settles.

```sh
python3 -m research forward_loom_bobbin_clone
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_clone.py
lake build Rule30.ForwardLoomBobbinCloneClosure
```
