# When can division and multiplication share a clock?

The [unframed call](Direct.md) divides the active population by five
and multiplies a pending population by five while echoing a bit. Its
two controller words look expensive. Can one of them be deleted by
choosing a better clock?

**For active unit 030403, passive unit 2 and write cursor 3, neither
controller can disappear.** [Lean checks this for every possible
phase history](../../../Rule30/BobbinLogicTailNoControl.lean). There
is no cap on the number of sweeps or heights of the intermediate
words. This applies to an exact single-pop, single-push call with
phase-preserving units. Changing the encoding or using nonempty
controllers remains possible.

## Why the edge of a word matters

A history gives the entering write cursor on each sweep. A unit is
transparent to this history when all the exit cursors agree with
the entering ones. Every repetition of the unit then sees exactly
the same history. Write U for an active unit and V for a passive
one. On a shared history the two desired changes would be

```text
U U U U U  →  U
V          →  V V V V V
```

A prefix remains a prefix on the same entering history. A suffix
remains a suffix on the same exit history because we can recover its
entering cursor by subtracting the count of threes in it. Suppose V
occurs as either edge of k copies of U. Increase k to a power of five
while preserving the matching edge. Repeating the shared history r
times would now make 5^r copies of V fit along the edge of a single
U. Choosing r large enough gives a contradiction.

[The separation theorem](../../../Rule30/BobbinLogicTailSeparate.lean)
also applies partway through the history. A matching edge at any cut
propagates through the remaining sweeps, giving the same contradiction.
It applies to every number of divider blocks at once and even to the
words of next-sweep emissions at a cut.

## Middle control

Without a middle word the two populations use one history. Try all five
possibilities on every sweep. The following checks prune every path
except one by depth five.

* A net cursor change across either unit invalidates transparency.
* An edge agreement is impossible by separation. The histories 040,
  042, 424 and 1402 encounter such agreements.
* The pair never reaches its joint target during the search.

The sole surviving prefix is 34034. The active output is
`412444044010121240` and the passive output is `124`.
Neither contains a 3. With no threes, phase 4 maps 0 to 4, 1 to 1,
2 to 0 and 4 to 12. So for the counts of 0, 1, 2 and 4 modulo five,
one step gives

```text
(z, o, t, f) → (t, o + f, f, z)
```

For any cursor 0 through 4 the number of threes in the next row
modulo five is respectively f, o + f, t, z, 0. In every state of
the resulting 15-state cycle for the two words, 4 is the sole
cursor that lets both words continue. The passive counts at the
next phase 4 are never all zero. Other phases only translate its
digits, so none can give five equal residues even on the last step.
[Lean proof of the infinite tail](../../../Rule30/BobbinLogicTailLock.lean).

## Terminal control

An empty terminal word forces the passive history to equal the active
history rotated by one sweep. [Rotating the divider](../../../Rule30/BobbinLogicTailCoupled.lean)
gives a common history with a new active unit. At cursor 3 this unit
is the first row of five 030403 units, namely
`3412401341230134023012402`. Its final 2 already matches the entire
passive unit. The edge obstruction applies before any further sweep.
This holds for every choice of head digit and every middle control.

## Checking other units by a finite graph

The [native graph search](tail_pulse.cpp) explores more units under
two restrictions. The mass of each unit is its number of emitted highs.
Each population must pass through mass one somewhere on the cycle,
independently of the other. Each intermediate mass must be at most
30, counting all five copies at the division. A cycle can last
arbitrarily many sweeps.

1. A state stores the cursor displacement and the emitted highs at
   cursor zero. Subtract the first high from every high and adjust
   the input cursor by that amount. [Lean identities](../../../Rule30/BobbinLogicTailPulse.lean)
   justify that translation even when one input is repeated five times.
2. For each population, start from the normalized singleton. Division
   processes five copies of a unit with nonzero displacement. Growth
   can record a fivefold repetition by retaining one of its copies.
   [Separate graphs](tail_pulse.hpp) keep every edge belonging to a
   cycle through the singleton with one such event.
3. In the product, allow every relative phase at a divider singleton,
   with the multiplier anywhere on its own graph. A shared phase fixes
   both transitions. Any periodic solution must use both event types
   inside a single strongly connected component.

| Search at mass 30 | Explored states | Retained states | Event edges |
| --- | ---: | ---: | ---: |
| Divider | 1,618,619 | 274,103 | 825 |
| Multiplier | 1,516,575 | 258,042 | 333 |

The 3,417,690 reached joint states split into 2,852,664 components.
No component has an internal event of either type. This is a native
enumeration with the two restrictions above. The unrestricted result
for the specific pair 030403 and 2 has a separate Lean proof. The
native search also recovers the 37-sweep multiplier used by the
[direct call](Direct.md) as a shortest history for taking 2 to
22222 within this mass bound.

```sh
lake build Rule30.BobbinLogicTailNoControl
python -m research.bobbin.logic_return.bobbin_logic_return_tail_pulse
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_pulse
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_pulse.cpp -o /tmp/tail-pulse
/tmp/tail-pulse 30
```

## What survives a new clock?

Keep the head digits 3 and 1, the initial cursor 3, the middle M
and the terminal T. Both input cases must use the same M and T.
Let each case take as many sweeps as it needs. It may issue any
new middle word and any nonempty terminal word. Even under these
conditions, [Lean proves](../../../Rule30/BobbinLogicTailBounds.lean)
that **T has to emit at least four highs on its first sweep**.
[The bound applies to a returning echo](../../../Rule30/BobbinLogicTailEcho.lean)
even when the new terminal only has to agree after one sweep.

Five 030403 units leave the first sweep as
`3412401341230134023012402`. Enumerating cursor-preserving continuations
from that row gives only [eight possible ten-sweep prefixes](../../../Rule30/BobbinLogicTailCandidates.lean).
No path gets back to 030403 sooner.

| Next cursor | Possible prefixes after the initial sweep |
| --- | --- |
| 3 | `3213002004`, `3213034241`, `3213034243`, `3213034440`, `3213034444` |
| 4 | `4034444132`, `4034444133`, `4034444444` |

The two heads leave cursors 4 and 0. Their difference survives M and
T because a word adds its number of threes modulo five to any entering
cursor. The next cursors have to be 3 and 4 respectively. Therefore
**the terminal must work with at least one prefix from each row**.

Given each proposed exit cursor q, subtract T's current number of
threes to recover the cursor p entering T. The growing unit must see p
too. Advance both it and T and check cursor preservation on the growing
unit. Discard histories in which T vanishes. Also discard
[perpetual phase-4 locks](../../../Rule30/BobbinLogicTailClock.lean)
when the three residual words contain no threes and their counts
force the divider to keep growing. The [full filter](../../../Rule30/BobbinLogicTailOptions.lean)
uses only the terminal displacement and the word it emits at cursor
zero. This covers all raw words that give the same pair.

The 780 pairs emitting zero through three highs all fail. At four
highs, just six of 3,125 pairs pass these necessary tests. All have
displacement 4, with images `0121`, `0122`, `0211`, `2121`,
`2211` and `2244`. All six require `4034444444` on the second arm.
A surviving prefix alone gives no returning controller.

```sh
lake build Rule30.BobbinLogicTailEcho
python -m research.bobbin.logic_return.bobbin_logic_return_tail_clock
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_clock
```
