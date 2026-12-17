# Testing for a halt along a moving path

Picking a slower speed for a continuously monitored cell cannot fix
the false alarms on the [Ring](../../compass/ring/README.md) pilot or the
[Queue](../../compass_queue/overview/README.md) one-rule example. On each layout and for
either bit, **some input that should remain silent displays that bit
on the chosen path**. Four silent inputs suffice for Ring and five for
Queue, including all choices of the initial detector location.

A path r(t) may move left, move right or hold at each tick. Its
distance from each outward-moving front must eventually exceed every
bound. This includes every rational velocity strictly between −1 and
+1, with arbitrary offset and rounding down. The path is fixed across
inputs. The proof allows an irregular sequence of moves.

The result concerns testing one bit at every tick starting at tick zero.
A longer pattern on a prescribed path, a test of several cells, an
input-dependent path or a clock enabling only some tests could behave
differently. The [serial timing result](../timed/README.md) still needs
an external schedule.

## Three ranges of starting positions

For the Queue example the one entry appends 1. The silent inputs
all contain at least one 1, so their tapes never empty. The Ring
pilot marks a one at phase 2. The empty tape and 0 never mark,
and 1 and 01 are phases of a six-step cycle with no mark.

| Layout | Leftmost one on first witness | Bounded range of starts | Adjacent right-moving rays |
| --- | ---: | ---: | --- |
| Queue | −898 on 1 | −898 through −45 | −44, −43 |
| Ring | −834 on empty | −834 through −17 | −16, −15 |

* Start farther left and the first witness supplies zero at tick zero.
  Upon crossing its left edge the path necessarily sees one. It can
  skip at most one cell, and the first two cells are one at every
  positive tick.
* In the bounded range keep every possible walk still missing the
  chosen bit on two silent trajectories at once. The set is empty by
  tick 10 for Queue on 1 and 11, and by tick 8 for Ring on 0 and 1.
  The Lean kernel checks the two packed calculations. The walks can
  use any sequence of the three moves.
* Start farther right and the path must meet at least one of the two
  indicated rays. Each ray carries **opposite bits at every tick** on
  two silent inputs. Both polarities therefore occur among silent
  inputs at the contact.

For Queue, 1000 and 10000 differ on −44. The other comparison uses
10000 and 10001 on −43. The proof extends the certified
[million-phase trace](../../../Rule30/CompassQueueAlarmEdge.lean) by one
more ray. The XOR of the control over one period complements that
ray. For Ring, 0 and 01 differ on −16, and the empty tape and 0
differ on −15. The actual periodic exterior has the same effect below
the origin as the alternating reference, including at all intermediate
ticks. Each comparison uses a rightmost difference that advances one
site per tick.

## Other direct signal tests

**Freely translated finite movies.** For any fixed Queue program
all inputs have the same finite spacetime patterns when the origin
can be anywhere. The same holds for Ring. Even a predicate on the
entire right half of a row through any fixed finite number of ticks
has an input-independent existence verdict. This includes finite
glider trajectories of any fixed shape. It extends the [single-word
argument](../../../Rule30/CookQueue.lean) by choosing a recurrent moving suffix
that contains all required samples.

**Persistent gliders.** For any Rule 30 input with a leftmost one,
the pair of adjacent cells on any periodic movement schedule of
strictly intermediate velocity cannot eventually repeat. This holds
for every proposed repetition period. A separate theorem rules out
a returning strip of width 2p sampled only every p ticks and shifted
by any fixed d with |d| < p. It allows the samples to repeat only
after many such shifts. These results concern the specified widths
throughout the infinite future.

The reason is left permutivity. Two adjacent readings at each tick
along a path from time s through s+n determine the earlier interval
from r(s+n)−n through r(s)+1 at time s. A translated repeat would
force agreement there with an earlier or later copy. For sufficiently
large n this interval reaches the site where one copy has its first
one and the other is still blank.

For positive velocity with right moves and holds, a single cell sees
both bits arbitrarily late on any input with a leftmost one. If the
reading stayed zero, a one just to its right could persist through
holds and prevent the next right move. Hence the right neighbor would
have to stay zero too. If the reading stayed one, every hold would
force a zero just to the left, and right moves would toggle this
neighbor. Either case would make two neighboring readings periodic.

## Verification

Import [TransitDriftMovie](../../../Rule30/TransitDriftMovie.lean). In
`Rule30.Transit.Drift` the main theorems are `Binary.noCell`,
`Hex.noCell`, `Route.inside`, `line`, `recover`, `Route.aperiodic`,
`Route.noGlider`, `strobe`, `Rising.both`, `Rising.switches`,
`Movie.queue` and `Movie.ring`.

    make orbit_fast
    python3 -m research transit_drift --backend avx512
    python3 -m unittest discover -s tests -p 'test_transit_drift.py'

The independent replay enumerates the reachable absolute sites
directly. The last possible paths avoiding zero disappear at ticks
9 and 8 on Queue and Ring respectively. Those avoiding one disappear
at tick 7 in both cases. AVX-512 also checked the Queue input
differences and the first 128 ticks of both Ring comparisons.
The all-time statements are separate Lean proofs.
