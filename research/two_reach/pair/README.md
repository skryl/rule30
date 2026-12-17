# Feedback through two actual counter bits

`Rule30.TwoReachPair` proves a two-instruction transition for every
finite two-counter table. The two counter parities pass physically
from one pair to the next. There is one continuous Rule 30 orbit,
with a moving readout. The initial tape uses no simulated trajectory
or guessed halting time.

## What is stored and what is recomputed

At the start of pair `i`, relative sites 7 and 4 hold the low bits
of X and Y after `2*i` Minsky instructions. Separate formulas ask for
the current label and whether X and Y are at least 2. They use the
original input and program literals. The formulas end at the **start**
of the pair. Nothing asks which instruction will execute second.

Replace a counter `z` temporarily by `z % 2 + 2*[z >= 2]`. The
representative agrees with the full value if it is below 2. Otherwise
it is also at least 2. Two consecutive ordinary instructions have the
same branch choices and signed changes on these representatives as
on the full counters. In particular, when the starting high part is
zero, the actual stored bit decides whether a decrement takes its
zero exit. The second instruction can write the other counter.

The compiler uses a constant two-step transition table for each
of the four parity inputs and each possible label and high-part
combination. It emits all these alternatives. The actual input
and the true path never specialize that lookup.

## Physical interface

For a program with `M` labels, one pair uses `4*M` slots. Slot
`4*pc + [X >= 2] + 2*[Y >= 2]` is the only one enabled.

* `formula_iff` and `query_iff` prove the slot test by a balanced
  endpoint formula. Each pin is constant, an entry bit or a
  threshold of just one original operand.
* The slot first toggles the X site on a match. Its second half
  undoes that toggle and applies the two-step update on a match.
  Both halves are identity on a miss. `pulse_iff` proves that the
  change of site 7 before and after the first half singles out
  the enabled slot.
* `transition` gives the next two physical parities from that slot
  and the preceding two physical parities. `control` recovers every
  label, including the intermediate label, from the current block.
  `full` and `all_steps` recover both full counters by integrating
  the signed changes from the known original input.
* `schedule` fixes sampling geometry for a given label count and
  entry. A slot whose compiled question has `L` Barrington pins
  takes `2*(82 + 18*L)` turns. After `N` turns the packet begins
  at site `-6*N` and the date is `13*N`. `finite_read` proves the
  same readout through any finite prefix using the first `19*N`
  western sites and eight initial packet cells, with blank exterior.

## Aperiodic growth and causal edits

`Grow` has six labels. A nonempty sender gives a unit to the other
counter. An empty sender reloads itself with one and changes
direction. Starting at X = 0, Y = 1, phase `j` has `j` transfers
and one reload. Both counters can be arbitrarily large at the
same time (`both_unbounded`). Both parities toggle on a transfer.
One stays fixed at a reload. The gaps between reloads grow without
bound, excluding every eventual period of the actual two sampled
cells (`raw_nonperiodic`).

At every even phase's reload, the physical pair is `(0,1)`. In
the ordinary orbit DEC X takes the zero exit and INC X follows.
The next low bits are `(1,1)`. Flipping only site 7 at the pair
boundary makes the register take the positive exit and select INC Y.
The next bits are `(0,0)`. `Grow.two_sites` proves the two
outcomes at arbitrarily late junctions. The general one-cell
comparison is `steer`.

For changes that preserve every future pair's starting label and
two high-part comparisons, `alternate` and `altered_iff` prove
continued agreement with an alternate run. The three-label
`Loop` example starts with X = 0, Y = 3. DEC X chooses INC Y on
positive and INC X on zero. Editing at pair `4*k` reverses every
future such choice (`Loop.opposite`). The actual X bit differs at
every later boundary. The Y bit differs exactly after odd numbers
of pairs (`Loop.influence`).

## Scope and tests

The general construction uses an infinite, computable stock of
literal queries. It is expensive and need not be ultimately
periodic. Only the two low bits persist. The higher tests and
starting label are recomputed, so a general post-edit orbit can
diverge from the intended alternative after the first pair. The
six-label example proves the immediate response. The stronger
all-future response has a separate compatibility hypothesis.
The readout uses a moving clock and the program. These results
leave the unbounded writable store and a fixed alarm open.

`two_reach_pair.py` and `tests/python/two_reach/test_two_reach_pair.py` check
two-step representatives, endpoint query formulas and the first
60 growth phases. With `orbit_fast` and `preload_fast` present,
the tests also compare two raw 97,968-tick cones for the ordinary
and edited first pair of the six-label program.
