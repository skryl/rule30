# Allowing temporary differences between returned controllers

The [unframed two-stack compiler](Direct.md) requires its controllers
to work again after every command. A word at a handoff may now differ
from the one originally installed. **It is enough that both words
produce the same next sweep at cursor zero.** Lean proves the relaxed
test works for arbitrary finite inputs and indefinitely many commands,
if a table passes. No passing table is known.

This larger search still needs only **one finite word** per cyclic tag
program. For the specified three-way phase paths, a native search has
excluded seed lengths up to **23**, independently of the length of the
program or its appendants. Both the empty and nonempty pending-stack
cases are part of the test. The result concerns the five-rule Bobbin
source. It leaves controller existence and the physical universality
question open.

## Why the extra sweep works

A block of high residues sends an entering cursor p to an exiting
cursor q and prints an ordered list of new residues. Changing p adds
the same offset modulo five to q and every printed residue.
Consequently equality of the cursor-zero results implies equality
at any entering cursor, inside **any** surrounding tape.

For example, an extra five consecutive threes make a full turn of
the cursor without emitting a high. Two handoffs that differ only
by this insertion agree after the next sweep. The check uses the
whole one-sweep result, including the write cursor.

The first checkpoint is now one sweep later. Every following
checkpoint moves by that same single sweep. A command that took 81
sweeps still takes 81 sweeps, and the initial binary tape is unchanged.
The source executes all these sweeps itself.

* [Fold](../../../Rule30/BobbinLogicReturnCallsAgesDirectFold.lean)
  proves contextual equivalence and the shifted command law.
* [Cycle](../../../Rule30/BobbinLogicReturnCallsAgesDirectCycle.lean)
  covers both stack changes and includes the literal return criterion.
* [Result](../../../Rule30/BobbinLogicReturnCallsAgesDirectResult.lean)
  verifies the binary checkpoints and both directions of queue
  exhaustion under the new criterion.

## Recovering the controller table

Choose a phase j whose appendant is nonempty. The seed is the list
printed at cursor zero by that phase's last control word when the
pending stack is empty. The word itself can be much longer than this
list.

All middle words have cursor displacement 1 and all last words have
displacement 3. Write M and L for their cursor-zero lists. The
normalized joined word printed by a stack change is
`M ++ shift₁(L)`, where the shift adds one to each residue.

The echo block can be recovered from this joined word. Trialing its
single-bit echo of a one gives `M ++ [2] ++ shift₁(L)`. The
normalized M cannot end in a two. If it did, the branch that clears
the middle word at end of stack would instead print a suffix
containing `030403`, which still emits highs on the next sweep.
The common suffix of the two trials therefore recovers the position
of the cut and hence both words. The trial is used only in the
mathematical reconstruction.

The two data branches at j give both possible pending flags. Stepping
with zero data from each of them visits every phase with that flag.
This recovers all last words, all echo programs, then all active middle
words. Choosing canonical representatives gives a candidate program
table. The checker verifies all required branches, including those
unused during reconstruction.

[Normal forms](../../../Rule30/BobbinLogicReturnCallsAgesDirectForm.lean) ·
[Echo split](../../../Rule30/BobbinLogicReturnCallsAgesDirectDecode.lean) ·
[Equivalent tables](../../../Rule30/BobbinLogicReturnCallsAgesDirectTransport.lean) ·
[Final controls](../../../Rule30/BobbinLogicReturnCallsAgesDirectLast.lean) ·
[Middle controls](../../../Rule30/BobbinLogicReturnCallsAgesDirectMiddle.lean) ·
[Exact search reduction](../../../Rule30/BobbinLogicReturnCallsAgesDirectSeed.lean)

## Reproducing the search

The zero and end branches share a property across all appendant
lengths. Their first 72 incoming and exiting phases are independent
of the extra padding for long pushes. The
[filter proof](../../../Rule30/BobbinLogicReturnCallsAgesDirectFilter.lean)
shows that every possible seed has to meet both prefix conditions.
The first 72 phases alone gave 65,196 partial matches through length
23 in the [native search](tail_search.cpp). None passed all 72
phases. This last finite enumeration was executed outside Lean.

```sh
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/tail_search.cpp -o /tmp/tail-search
python -m research.bobbin.logic_return.bobbin_logic_return_fold --constraints | /tmp/tail-search 23
python -m research.bobbin.logic_return.bobbin_logic_return_fold --table 01 '' 0 --phase 0 --seed 01234
python -m unittest tests.python.bobbin.test_bobbin_logic_return_fold
lake build Rule30.BobbinLogicReturnCallsAgesDirectFilter
```

The sample seed is rejected. The
[Python checker](bobbin_logic_return_fold.py) performs the same
reconstruction and branch checks as the Lean criterion.
