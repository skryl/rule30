# One unframed Bobbin call with three outcomes

A single pair of control words now handles a low bit, a high bit and
an empty active stack. The same call works on stacks of any length,
including when the appendant is longer than the queue. The three
outcomes take the same number of sweeps. The five binary appendants
stay fixed throughout.

This simplifies the [framed construction](Tail.md). For one appended
bit the data call drops from 162 to 81 sweeps. For two bits it drops
from 236 to 87. Each active bit needs only one digit and neither stack
has an end marker. A direct stack change costs 81 sweeps or more,
depending on the longest appendant.

The open problem is **returning the controls**. Lean proves a finite
check sufficient for arbitrary cyclic tag execution on these five
rules. We have a compiler for each individual call with chosen
continuations, but no closed controller table passing the check.
This does not establish universality or a new physical Rule 30 alarm.

## Replay

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_direct
python -m research.bobbin.logic_return.bobbin_logic_return_tail_direct --front '' --pending 011
python -m research.bobbin.logic_return.bobbin_logic_return_tail_direct --front '' --pending '' --empty
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_direct
lake build Rule30.BobbinLogicTailDirectResult
```

The [replay](bobbin_logic_return_tail_direct.py) stores common binary
substrings once and applies the original five appendants to the whole
queue. The default example starts with 27,767,246,998 bits. After
79,357,719,748 commands in 87 sweeps it checks every high and the
write cursor. The [tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_direct.py)
also run all three branches of one controller with three distinct
continuations. Choosing a branch requires no intervention during a run.

| Active | Pending | Appendants on 0, 1 | Operation | New active | New pending |
| --- | --- | --- | --- | --- | --- |
| 010 | 011 | empty, 1 | Drop 0 | 10 | 011 |
| 110 | 011 | empty, 1 | Drop 1 and append 1 | 10 | 0111 |
| empty | 011 | empty, 1 | Change stacks | 110 | empty |
| empty | empty, flagged | empty, 1 | Drain the source | empty | empty |

## How the branches meet

At the boundary between calls, the write cursor is 3 and the residues
of all the high bits form this word.

```text
(030403)^X    middle control    2^Y    terminal control
```

Read the active word as base five with the first bit least significant.
Encode 0 as digit 3 and 1 as digit 1. The result is X. Do the same
with the reversed pending word to get Y. The empty word has value 0.

* When X is positive its low digit selects a branch and the remaining
  units divide by five. To push a word of length m, every old 2
  produces 5^m twos. The middle control emits a new low part a given by
  the value of the reversed appendant. The new Y equals a + 5^m Y.
* When X is zero, the fixed incoming history has no active units to
  cross. Every 2 now produces a complete 030403 unit. The middle
  control vanishes and the terminal control emits the next two control
  words. This transfers all the pending bits in reverse order.
* A pending-empty flag is part of the active program. If both stacks
  are empty, the terminal control on that path emits no new highs.
  This yields exhaustion of the ordinary binary queue.

The [three-way dispatcher](../../../Rule30/BobbinLogicTailTriple.lean)
uses six cursor phases to separate data from end. Shared packets
survive on both data branches. Separate terminal packets survive
only on end. One further sweep turns the shared packets into arbitrary
inputs to the six-sweep two-way selector. The three histories all
preserve a passive 2. The [routes](../../../Rule30/BobbinLogicTailRoute.lean)
and [adapters](../../../Rule30/BobbinLogicTailAdapter.lean) connect
both sides to the divider and close the cursor at 3. This leaves 68
sweeps for a passive operation in an 81-sweep call. Each multiplication
by five takes 37 sweeps. For maximum appendant length m we insert
max(0, 37m − 68) extra sweeps, the same on all paths.

## What would close the loop

[Direct.ready and Direct.run](../../../Rule30/BobbinLogicTailDirect.lean)
construct the controls for arbitrary successor words and establish an
actual sweep identity. [Direct.check](../../../Rule30/BobbinLogicTailDirectCycle.lean)
requires three controller pairs per cyclic tag phase. Two pairs handle
the two pending flags. The third echoes bits to reverse the transferred
stack a second time and restore FIFO order. Each pair has three paths
and two words, giving 18 tests per phase. If the same table renews
these words, [Direct.verified](../../../Rule30/BobbinLogicTailDirectResult.lean)
equates binary source exhaustion with cyclic tag exhaustion on every input.

To reproduce a bounded search for the final word of the echo pair,
use the [native search](tail_search.cpp) with the two data branches.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_search.cpp -o /tmp/tail-search
python -m research.bobbin.logic_return.bobbin_logic_return_tail_direct --constraints | grep direct-last-10 | /tmp/tail-search 22
```

Of 22,244 partial matches, none achieves both required full cursor
paths. This excludes words emitting at most 22 highs in the first
sweep for this exact choice of paths. The bound concerns emitted
highs, so it allows arbitrarily many silent 3 residues. Other paths
and longer words remain open.

## Letting the passive history vary

We can remove the specific passive phase path from this search.
Suppose the terminal word T must regenerate itself, and may also
emit k of the low digit's copies of 2. A candidate consists of a
cursor displacement r and the word v of highs emitted by T at
cursor zero. These two values determine its response at every
cursor. They suffice even when the returning terminal only becomes
identical after one more sweep.

At a prescribed exit history q followed by e, the terminal's entry
cursor must be p = q − r modulo five. The first emitted word w is
v shifted by p. For each remaining exit phase in e, subtract the
current number of 3 residues modulo five and use the resulting
cursor to emit the next row. This determines the entire incoming
history without guessing it. The following two tests are necessary
and sufficient for the terminal portion of both echo data paths.

1. The inferred history must carry one 2 into five twos with no
   change to any boundary phase.
2. At p, the final word must reproduce cursor q and k copies of
   p + 1 followed by w. This is the first sweep of k twos and T.

[Infer.complete](../../../Rule30/BobbinLogicTailInfer.lean) proves
the reduction in both directions. [Infer.required](../../../Rule30/BobbinLogicTailInfer.lean)
applies it to a returning unframed echo. The middle control and the
switch on an empty stack still need separate checks.

The [fixture](tail_family.txt) contains 163 pairs of divider histories.
Each line gives the index, both post-pop histories, both digits, both
pre-pop histories, the unit and the final unit-building suffix. The
[reference implementation](bobbin_logic_return_tail_infer.py) verifies
both head erasures, both bulk divisions and the conversion from a 2
to the chosen unit on each line. Entry 112 is the unframed design
above, ordered by increasing digit.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_infer.cpp -o /tmp/tail-infer
python -m research.bobbin.logic_return.bobbin_logic_return_tail_infer --jobs --pair 112 | /tmp/tail-infer 15
python -m research.bobbin.logic_return.bobbin_logic_return_tail_infer --jobs | /tmp/tail-infer 11
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_infer
```

The [native search](tail_infer.cpp) allows each terminal share to
range independently from zero to that branch's full digit. It
propagates the first eight inferred phases backwards along the seed
word. A bit mask covers every cursor choice and all strings of up
to three extra leading letters. The two branches must both pass the
mask for the same seed. AVX-512 and AVX2 builds test the masks in
parallel. Every survivor undergoes the full word and cursor tests.

There were no hits through 15 emitted highs on entry 112, with
58,396,048 full probes. Across all 163 pairs there were no hits through
11 emitted highs, with 17,211,728 full probes. These are reproducible
bounded searches. Lean verifies the reduction, while the native
enumeration is checked separately against small reference cases.
Larger controllers, different divider histories and other passive
storage units remain possible.

The [shared clock proof](Pulse.md) also rules out deleting either
controller for these units and cursor, independently of the chosen
number of sweeps. A return using both controls remains open.
