# How much can a returning controller hide?

A program that leaves extra words behind on every step might still
work if those words give exactly the same response to every future
input. For a fixed-cost unary decrement this would require something
stronger. **Every single target word must admit equivalent words
with arbitrarily many emitted highs.** Lean now proves this condition
and rules it out for several classes of controllers.

The result concerns the original [five-rule Bobbin source](../../forward_loom_bobbin/fifo/README.md).
It applies to a fixed number of sweeps per decrement and counts
represented by repetitions of one fixed word. The [base-five division
route](CM2.md) changes the count by a different operation. It remains
open. The finite tests below distinguish phase actions. They do not
monitor a Rule 30 run or trigger a halt.

## The action and the test

Feed any finite sequence of entering write phases to a segment W.
On each sweep the segment leaves an exit phase and a new word.
Compare two segments by comparing the entire list of exit phases
for **every** sequence. Call them equivalent when these lists agree.

At entering cursor zero, record the next cursor and the ordered
list of new high residues. This list is the normalized word.
Its length, called mass, is the number of new highs at every entering
cursor. Changing the cursor to p adds p modulo five to every new
residue and to the exit cursor. Thus the cursor-zero result completely
determines the action. For example, a group of five consecutive
letters 3 can disappear without changing either part of the result.

[Normal.determines](../../../Rule30/BobbinLogicReturnNormal.lean)
gives a certificate for the converse at a target W. For every
nonempty suffix of its normalized word and every wrong leading digit d,
find a path with two properties.

1. The chosen suffix leaves no productive descendants.
2. A single leading d still has a productive descendant.

Here productive means a digit other than 3. By the [infinite order
result](../logic_energy/README.md), an equivalent segment cannot
have a productive descendant on a path where the target has none.
Any continuation behind d leaves the leading descendant intact. The
test therefore excludes **every** such competitor, without a bound
on its length. Cancel the forced common first letter and repeat.
A successful certificate proves the normalized words must be
identical.

For targets with at most four normalized letters,
[Lean checks all cases](../../../Rule30/BobbinLogicReturnNormalSmall.lean).
Subtract d modulo five to reduce every wrong alternative to zero.
Pad the suffix up to length four. Killing an extended word also
kills its prefix. This leaves 500 cases covered by 22 tests. The
four rows of packed bytes in the proof select tests, each of which
the kernel verifies.

The [Python search](bobbin_logic_return_normal.py) also checks all
15,624 shifted tests through length six. The longest certificate path
in that survey has seven phases. A failed search is inconclusive.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_normal 31430
python -m research.bobbin.logic_return.bobbin_logic_return_normal --limit 6
python -m research.bobbin.logic_return.bobbin_logic_return_normal --table
python -m unittest tests.python.bobbin.test_bobbin_logic_return_normal
lake build Rule30.BobbinLogicReturnNormalSmall
```

The example word 31430 produces cursor 2 and normalized word 3342.
For an alternative starting with 4, the path 1012 clears 3342 while
a descendant of the 4 survives. The other 15 tests handle every
remaining suffix and wrong digit.

## Why one certificate rules out a countdown

Suppose the counter states have a fixed cursor and words L Uⁿ R.
Each step from n+1 must reproduce the cursor and an action equivalent
to the state at n. The number of sweeps h is fixed. Assume U emits at
least one high.

Take m to be a multiple of 5ʰ. The [common phase argument](Countdown.md)
shows that running m steps from m and from zero uses the same write
phases. At the end, the zero run has word AB while the m run has
word ADB. Both A and B are identical between the runs. By assumption
ADB is equivalent to LR. Its mass is at least the mass of AB.

The zero run eventually escapes every finite list of actions. A word
of mass k always has an equivalent encoding with at most 5k + 4
letters, obtained by steering to the same cursor-zero result. The
mass of AB must therefore grow beyond every bound. The same is true
of the representatives ADB of LR. Moving any fixed number of units
into L extends this [unboundedness requirement](../../../Rule30/BobbinLogicReturnNormalCut.lean)
to **every** target count.

Thus a single certificate at any count rules out the proposed
countdown. A certificate at zero covers every productive U, every
cut in the same zero word, every starting cursor and every h.

## Controllers with arbitrary binary programs

For a second test, take two different entering phases p and q.
Each normalized letter can become a 3 under at most one of them.
Consequently the sum of the two child masses is at least the
parent mass. If both children's actions have bounded representatives,
the [parent does too](../../../Rule30/BobbinLogicReturnNormalTwo.lean).

Choose two residues i and j a distance two apart modulo five. Use
any normalized word made of a run of i, any binary program encoded
as blocks of five i or five j, then a run of j. Both outside lengths
and the entire program are arbitrary. With i = 0 and j = 2, one
example is

    000 | 22222 00000 22222 22222 | 22

Choose p to turn i into 3. Each five-letter block now either
disappears with five cursor advances or prints five identical
digits without moving the cursor. The leading run sets the phase.
All printed digits coincide. At q, turn j into 3 instead. The
last run now only affects the final cursor. In each case the next
normalized word is a constant run, whose action determines it
exactly by a one-phase test at each suffix.
[Lean proves the exclusion](../../../Rule30/BobbinLogicReturnNormalBanks.lean)
for every such program and every position of the register.

The unrestricted question is whether every phase action has
bounded normalized representatives. Neither the finite survey nor
the binary program family settles it.
