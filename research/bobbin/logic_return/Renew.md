# Can a controller replenish a section of itself?

The [base-25 stack](Base25Switch.md) can consume a low digit and
emit a controller for the next step. Compiling a new controller for
every possible future is too expensive for an unbounded computation.
The test here asks for less than literal regeneration. A section
can become any other section in a collection, with different words
on both sides. Both active low digits must have a successor. The
empty-stack case and all exit clocks are left free.

The tests exclude small choices for two specific pairs of input
histories. They leave universality open. In particular, a protocol
that needs only one available digit at a state, splits the next
section across separate locations or uses different histories can
avoid the hypotheses.

## What survives one step?

Normalize a section C by recording the high symbols emitted by one
sweep at initial phase zero. Write this word as W and call its length
the mass. A nonzero initial phase adds that phase to every symbol of
W modulo five. The raw lengths of C and its two output flanks are
unrestricted.

If a pop sends C to L ++ D ++ R, then a further sweep at zero
has to reveal the normalized word of D as a contiguous block. Its
symbols can all be shifted by the outgoing phase of L. The same
condition holds for output equality after one normalization. The
test scans every position and accepts every common displacement.
When a controller can change, one step keeps a candidate only if
**both** branches can still embed some surviving successor. Successors
can differ between branches.

* [Renew](../../../Rule30/BobbinLogicTailRenew.lean) and
  [Graph](../../../Rule30/BobbinLogicTailRenewGraph.lean) prove this
  test is necessary. The theorem `Graph.persists` applies after any
  number of pruning rounds, including for infinite collections.
* [Short](../../../Rule30/BobbinLogicTailRenewShort.lean) and
  [State](../../../Rule30/BobbinLogicTailRenewState.lean) prove a
  lower bound in Lean. Every base-25 section in such a collection
  has mass at least six if all masses are positive. The waits have
  no bound.
* [Guard](../../../Rule30/BobbinLogicTailRenewGuard.lean) proves that
  mass zero is impossible for a middle section if the pending unit
  `[2]` must preserve its entering phase history. The obstruction
  holds for each of the four individual histories, before the wait.
  The native search below drops this pending-unit requirement.

## Which histories?

At the underscore insert any number of `00` pairs. Each arm chooses
its own number, independently at every step.

| Family | Digit | History entering the section |
| --- | --- | --- |
| Base 25 | 5 | `02401441402211124444110311200204441113141044_1` |
| Base 25 | 4 | `33441202002200104124432321200204441113141044_1` |
| Unit 230022 | 1 | `42430241121144444444444441134441044411_040` |
| Unit 230022 | 2 | `034110300414143144444104444411_1444100` |

The [230022 schedules](../../../Rule30/BobbinLogicReturnPressureShort.lean)
align when digit 2 waits two extra pairs. For example, waits 5 and 7
give two 51-sweep branches. `Graph.shortPath` and `Graph.base25`
connect these histories to the corresponding Lean schedules.

## Native search

The [C++ program](tail_renew.cpp) visits all **61,035,155** words of
mass 1 through 11 per family. In `copy` mode a section must return a
translated copy of itself on both arms. In `closed` mode the copy can
change to any other section within the mass bound. Both modes allow
waits of 0 through 63 pairs. No candidate survived either mode.

| Family | One round | Two | Three | Four | Five | Six |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Base 25 | 5,032,483 | 316,771 | 19,132 | 926 | 12 | 0 |
| Unit 230022 | 15,938,714 | 1,363,037 | 39,465 | 2,767 | 6 | 0 |

These are reproducible search counts for `closed`. Lean proves the
necessary conditions. It does not certify the C++ enumeration.

The `escape` run allows the successor to exceed the mass cutoff,
keeping any branch producing a longer output. It also keeps a branch
if the complete pre-suffix word has yet to repeat by the wait limit.
Only exact repeated words justify truncating the wait orbit, by
`Graph.periodic`. After pruning, 92,370 base-25 and 77,064 unit-230022
words remain unresolved. Both sets start at mass seven. A live entry
can still fail to realize a controller.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_renew.cpp -o /tmp/tail-renew
for family in base25 230022; do
    for mode in copy closed escape; do
        /tmp/tail-renew "$family" 11 64 "$mode"
    done
done
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_renew
lake build Rule30.BobbinLogicTailRenewState Rule30.BobbinLogicTailRenewGuard
```

For smaller runs, append `--list` to print every surviving word.
The unit tests compare the full sets through mass six with a separate
Python replay of the five-rule sweeps.

## Keeping a second population unchanged

A separate [prefix search](tail_neutral.cpp) retains the pending
unit condition from `Graph.passiveGuard`. It drops all conditions on
controller renewal and on the data produced. Let M be the middle
word. Its phase shift r at zero fixes the first input to the pending
unit. Its normalized high word W fixes all the later inputs. The
first nine positions of each pending history can be tested by a
finite table with 5⁸ entries. At each W the program intersects the
sets of valid r for the two arms and follows the full pre-wait
histories only for surviving choices.

Each run visits the empty word and every W through mass 14. Testing
the unmodified `[2]` on both arms gave the following native counts.

| Family | Words | Survive nine sweeps | Reach first wait on both arms |
| --- | ---: | ---: | ---: |
| Base 25 | 7,629,394,531 | 34,395,371 | 0 |
| Unit 230022 | 7,629,394,531 | 74,302,903 | 0 |

This failure occurs before any choice of wait duration. It applies
to a single common middle word preparing both histories with
phase-preserving `[2]` storage. Changing the pending representation
or coupling the two populations could bypass the condition. The
search accepts a different trial word as its third argument and a
shorter test depth as its fourth. Passing only checks phase neutrality,
so a candidate might still erase all data.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_neutral.cpp -o /tmp/tail-neutral
/tmp/tail-neutral base25 14
/tmp/tail-neutral 230022 14
/tmp/tail-neutral 230022 4 14 4 --list
```
