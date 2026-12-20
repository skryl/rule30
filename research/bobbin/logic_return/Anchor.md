# Finding a controller that returns

The [two-counter compiler](CM2.md) can execute a fixed number of
instructions. To remove that budget, a proposed cycle must regenerate
the control words on its visits to a label. We can now turn the exact
word equations along a chosen cycle into a search over marked letters.
This applies to arbitrary cycle lengths and includes increment steps.

## Try one equation

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_anchor
python -m research.bobbin.logic_return.bobbin_logic_return_anchor --start 23 --end 23 --extra 0 --cap 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_anchor
lake build Rule30.BobbinLogicReturnAnchorCM
```

The first run finds 55 high residues that return in four sweeps.
The incoming write phases are `2111` and the outgoing phases are
`1112`. Starting at phase 2 closes those histories on the ordinary
source. The second finds the word `1`, which returns as `01` on the
supplied history `23`. The latter illustrates prefix emission inside
a larger program and needs a source of those phases.

[The search](bobbin_logic_return_anchor.py) minimizes the length of
a path using pieces no longer than the cap. It checks the resulting
word by directly sweeping the FIFO. Missing a path excludes all words
of total length at most the cap for that equation. A longer piece may
still work. The phase space grows exponentially with the number of
sweeps. The examples are small enough to run directly.

## How a letter fixes a piece

Write `Sends s C t V` for the result of feeding the incoming phase
history s through controller C. Its exit phases are t, and its final
descendants are V. Suppose first that V = C. Every letter produces a
possibly empty contiguous part of the output. In a nonempty word at
least one letter covers its own position. To see this, scan until the
number of descendants of the scanned prefix first reaches the prefix
length. The last scanned letter supplies its own position.

Mark this letter i, the phase history at its left edge, and the offset
where the selected i appears in its descendants. Split those descendants
as `x i y`.

* Start with the queue y on the right of the marked letter. Each digit
  at its front forces the next digit of C. Read that digit, advance
  the history through it and append its descendants to the queue.
* At the left edge, start with the reverse of x and read toward the
  left. A letter acts bijectively on histories, so this direction
  also has just one possible next history.

If both queues empty, the two forced words together with i give a
returning piece. Its left and right phases are the endpoints of an arc.
Every key at height h consists of h phases, one letter and a position
less than 2^h. Thus there are at most 5^h · 5 · 2^h candidate keys,
each specifying at most one complete arc. Expanding a key can run
forever. The finite index by itself gives no decision procedure for
all possible labels.

[The queues](../../../Rule30/BobbinLogicReturnAnchor.lean) ·
[The exact path theorem](../../../Rule30/BobbinLogicReturnAnchorGraph.lean) ·
[Finite indices and uniqueness](../../../Rule30/BobbinLogicReturnAnchorKey.lean)

## From a marked letter to a counter cycle

An increment writes a zero at the front of a returning controller.
For a general extra word A the equation is `Sends s C t (A ++ C)`.
Choose the first letter covering its own position after allowing for
that prefix. Its left queue has to reach the prescribed entering
history and the reversed pending word A. The right side is an ordinary
forced queue followed by a path of returning pieces.

For consecutive instructions, suppose the first controller outputs
`A ++ D`, and the next expects history r at D. Supply the unique
history r' such that A changes r' to r. The combined history uses r'
for this second segment. The new extra prefix consists of A's
descendants at r' followed by the next instruction's own prefix.
At each intermediate cut we also check the required prefix is really
present. The combined equation alone could overlook a missing mark.

[Counter.regeneration](../../../Rule30/BobbinLogicReturnAnchorCM.lean)
proves that a chain of the original controller equations returns to
its starting triple exactly when all three combined equations and
their prefix checks hold. This includes any specified sequence of
increment and test outcomes. Finding consistent words for all visits
to each label and all possible branches of a universal program remains
open. The graph describes exact word regeneration. The more general
phase-equivalent and changing families in [CM2](CM2.md) remain available.

[Returning with a prefix](../../../Rule30/BobbinLogicReturnAnchorSpill.lean) ·
[Combining the steps](../../../Rule30/BobbinLogicReturnAnchorLoop.lean)
