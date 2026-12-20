# Matching both controllers on the same clock

Can one pair of middle and terminal controls drive the two data
arms of the [unframed stack design](Direct.md) with a free clock?
For the original units U = 030403 and V = 2, an exhaustive native
search found no solution with the middle emitting at most 20 highs
and the terminal at most 11 in one sweep. This includes controls
with arbitrary runs of silent 3 residues. The terminal must leave
some descendants at the end of each data call. The middle may be
completely consumed.

The result is specific to those units, the two digits 3 and 1 and
the initial cursor 3 in the five-rule source. The search does not
bound the period a successful call could have. Every rejected pair
fails after a finite prefix regardless of the time budget. Larger
controls and other ways of encoding the queue remain open.

## A restriction that applies at every size

Assume the middle M returns itself on a data call with a copies of V
after it, where 0 ≤ a ≤ 3. The remaining copies of the new digit
can come from the terminal. The passive unit V must produce five
copies. Both parts see the **same exit phases**. Reading a suffix
backwards from its exit phases determines exactly what it emits.

Suppose M already ended in k copies of V for k positive.
Its output must end with 5k copies. After removing the a new ones,
M itself must end with at least k + 1 copies. Repeating this
argument contradicts finite length. The
[suffix proof](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismSuffix.lean)
works even if the coincidence first appears halfway through the
call. Shifting the observation point by one ordinary sweep handles
[one-sweep equality](Fold.md). With V = 2, neither segment can
be a suffix of the other at any such
[cut](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismCut.lean).

For the two data inlets 4 and 0 this excludes a returning middle
emitting [one high](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismOne.lean).
With two highs, a short prefix leaves seven cases that can get
stuck at cursor four. There, each 0 becomes 4, each 1 stays 1,
each 2 becomes 0 and each 4 becomes 12. On a word without threes,
15 iterations insert five ones before each non-1 symbol. An attempted
phase-one escape turns those inserted ones into groups of five
threes, which disappear on the next sweep without changing a cursor.

[Ring.repeats](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismRing.lean)
proves the normalized word after phase one repeats with that same
period. The kernel checks the finite set of possible escapes in
[minimumThree](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismTwo.lean).
Thus the returning middle needs **at least three emitted highs** even
without any assumption on the terminal, all later phases or the
number of sweeps. This separate Lean result requires middle renewal,
a condition relaxed for the larger native search.

## Connecting the two data arms

The [eight possible divider prefixes](../../../Rule30/BobbinLogicTailCandidates.lean)
are ten phases each, starting just after the initial cursor 3.
Passing the low digit through this prefix determines the middle's
inlet. Both arms use the same M and T, so their cursor shifts at
zero must add to 4 modulo five. The zero branch then uses one of
the first five prefixes, the one branch one of the last three.

1. The [terminal scanner](tail_clock.cpp) works backwards from each
   possible prefix to infer the ten phases entering T. These are
   also the phases leaving M because the intervening V preserves
   every phase. Its treatment of long runs of phase four uses
   [period compression](../../../Rule30/BobbinLogicTailCompress.lean).
2. The [middle scanner](tail_search.cpp) searches for normalized
   words with both required phase transformations at once. It
   meets two half-word searches on eight phases per arm, then replays
   each full candidate to check all phases.
3. [Orbit.screened](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismJoint.lean)
   proves both path requirements and a necessary replay test. Start
   with a separate segment for the leading digit, five copies of U,
   M, one copy of V and T. All phases come from the
   [ordinary source update](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismOrbit.lean).
   Reject immediately if either population changes a cursor. Also
   reject at cursor 4 when the head, M and T all lack threes. These
   words then continue without threes and the cursor cannot return
   to 3. A successful call or a replay reaching its budget without
   either contradiction stays in the candidate list.

## Reproduce the joint bound

```sh
cd research/bobbin/logic_return
g++ -std=c++17 -O3 -march=native tail_clock.cpp -o /tmp/tail-clock
g++ -std=c++17 -O3 -march=native tail_search.cpp -o /tmp/tail-search
/tmp/tail-clock 11 28 > /tmp/terminals.tsv
cd ../../..
python -m research.bobbin.logic_return.bobbin_logic_return_prism /tmp/terminals.tsv --runner /tmp/tail-search --mass 20
python -m unittest tests.python.bobbin.test_bobbin_logic_return_prism
lake build Rule30.BobbinLogicReturnCallsAgesDirectPrismJoint Rule30.BobbinLogicReturnCallsAgesDirectPrismTwo
```

| Check | Count |
| --- | ---: |
| Normalized terminal candidates | 24 |
| Pairs of ten-phase paths to match | 41 |
| Compatible middle and terminal pairs | 9,347 |
| Individual data calls reaching a permanent lock | 16,385 |
| Individual data calls breaking phase preservation | 2,309 |
| Pairs still possible after replay | 0 |

Each pair failed on at least one branch within 13 sweeps.
The [replay](bobbin_logic_return_prism.py) checks the terminal and
middle signatures independently before testing the autonomous runs.
The enumeration and its counts are computational results. Lean
verifies the criteria used to reject candidates.
