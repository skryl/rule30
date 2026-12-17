# Load the input from ordinary binary sites

The [westbound circuit](../frost_grid/README.md) now has a
mode in which **only the raw Rule 30 cells carry the input bits**.
Fix the tag table and input length. Changing any subset of the
payload leaves the entire initial auxiliary layer unchanged.

The fixed table still determines the circuit, and the length
determines the extent of its startup chains. These chains, their
memory, the westbound messages and the alarm are auxiliary. This
result concerns a product cellular automaton. A halt signal on
the binary Rule 30 projection alone remains open.

## A single-bit experiment

Take a one-rule tag table whose appendant is `1`. An input of
`0` leaves an empty queue on the first pop. An input of `1`
replaces itself forever.

The two product rows start identically everywhere except for the
**ordinary binary bit at site 21**. With that bit low, the first
observed alarm is due at zero on tick 33,554,432, followed by
another on tick 100,663,296. With that bit high the circuit stays
silent forever. Lean proves both the identity of all other initial
components and the infinite-time distinction.

## How the first update reads the pins

The default [Frost](../frost/README.md) layout is unchanged.
A second layout places the fixed header beginning at 15, a blank
separator, then the input in reverse spatial order. If the startup
chain has K binary dividers, input bit i occupies site K−i.
The rightmost bit is the first bit consumed.

Each initial post has an enable bit. On the first ordinary tick the
post moves one site east, with both its original position and the
destination visible in that destination's three-site neighborhood.
Its first data choice comes from the right binary pin and the second
from the left. Instructions that have no data ignore those values.

The prefix suppresses all data-dependent pulses during this
initialization. The choice bits can be read while the binary
row performs its first Rule 30 update. All enables clear on
that same tick. From then on the complete product state agrees
with a circuit that already had the payload in its counters'
configuration. No later loading or external actions occur.

## What the raw row controls

The rank sequence in [Frost](../frost/README.md) survives any
binary layout with a first one at site 15 and blanks beyond K.
Moving the data can move the flag contacts without changing the
sequence of ranks. The change to the startup rule is what makes
each input bit control the computation. After startup the active
flags still expire on real high cells of the unedited binary row.

## Replay

```sh
python -m research track_chime_frost --pins --count 3
python -m unittest discover -s tests -p test_track_chime_frost.py
```

In pin mode the [native runner](../../../native/track_chime_frost.cpp) receives
the packed binary seed and one fixed appendant bit per example.
There is no separate payload parameter. It extracts the initial
choice from the binary site and then uses the same sparse replay
as the original mode. The [test](../../../tests/python/track_chime/test_track_chime_frost.py)
compares all trial numbers and symbols in both layouts. The
examples advance through 536,870,940 binary ticks.

| Input | Appendant | Heads | First alarm set | Return due at zero |
| --- | --- | --- | ---: | ---: |
| 1 | 0 | 1, 0, empty | 134,217,751 | 268,435,456 |
| 1 | 1 | 1, 1, 1 | | |
| 0 | 0 | 0, empty, empty | 16,777,240 | 33,554,432 |
| 0 | 1 | 0, empty, empty | 16,777,233 | 33,554,432 |

## Lean checks

* [Seed](../../../Rule30/TrackChimeFrostSeed.lean) makes the clock proof
  parametric in the binary layout, with the old layout as default.
* [Row](../../../Rule30/TrackChimeFrostPinRow.lean) proves one raw pin per
  payload bit and defines the template from the length alone.
* [Quiet](../../../Rule30/TrackChimeFrostPinQuiet.lean) and
  [Socket](../../../Rule30/TrackChimeFrostPinSocket.lean) verify that the
  pins have time to load and reach the correct filters.
* [Rule](../../../Rule30/TrackChimeFrostPinRule.lean) gives the finite
  radius-one rule, its quiescent exterior and `Pin.running`, the
  full-state equivalence after the first tick.
* [Result](../../../Rule30/TrackChimeFrostPinResult.lean) gives `Pin.pins`,
  `Pin.walls`, `Pin.onePin`, `Pin.distinction`, and the auxiliary
  two-counter halting equivalences `Pin.universal` and
  `Pin.skipped` for the [fixed five-rule source](../../penta/overview/README.md).
