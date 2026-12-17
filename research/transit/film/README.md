# Two readings along a moving path

On the [Queue](../../compass_queue/overview/README.md) one-rule example and the
[Ring](../../compass/ring/README.md) pilot, a continuously active two-bit halt
test still produces false alarms. This extends the
[single-bit result](../drift/README.md).

At each tick t the observer reads the site r(t). It also reads either
the site immediately to the right in that row or the original site
one tick later. The observer may use **any fixed predicate of these
two bits**. For each of the four pairs there is a silent input on
which that pair appears. A predicate accepting any pair therefore
gives a false positive. One accepting none misses a known event.

The path is the same for all inputs. It may hold or move by one site
in either direction on each tick. The quantities r(t)+t and t−r(t)
must both be unbounded above. Every line of rational speed strictly
between −1 and 1, with an arbitrary integer offset and rounding down,
has this property. No repetition of the steps is required.

This result leaves open larger observations along a prescribed path,
paths computed from the readings, tests with internal state, and
observers active only at selected times. In particular the
[serial observer](../timed/README.md) uses an external schedule.

## Why the path must cross a forbidden pair

Fix a target pair. At every position record the times at which
**all** chosen silent trajectories miss it. Any walk yielding no
false alarm has to stay within this set. Three checks cover the entire
integer range of starting sites.

| Installation | Incoming left strip | Finite start interval | Right strip |
| --- | --- | --- | --- |
| Queue | 32 cells from site −4994, moving left | −4992 to −20 | rays −18 through −34, moving right |
| Ring | 340 cells from site −12994, moving left | −12992 to −17 | rays −15 through −31, moving right |

* At the left strip a depth increases by zero, one or two on each
  tick. The same holds on the right when depth is measured leftward.
  A path starting outside or on one of the first two rays eventually
  traverses the strip. It can skip one depth at a time.
* The relevant portions of the incoming left prefixes return after
  16 ticks. The right strips have verified periods of 65,536 ticks
  on Queue and 4,096 ticks on Ring. A state of the finite search is
  a depth and a time residue. Both entry depths admit all avoiding
  phases. From each state increase time by one and follow **all three**
  possible depth changes that still avoid the pair.
* The Lean checker verifies closure of a proposed set of reachable
  states, including steps that wait at the same depth. Neither of
  the last two depths has a reachable state. This proves the cut
  for arbitrarily late arrival times.
* For starts in the middle, evolving all surviving positions together
  eliminates every possible walk by tick 15 on Queue or 45 on Ring.
  Temporal pairs may read the next tick as well. These bounds are
  specific to the middle interval.

For Queue, all twelve silent witnesses contain a one, which the
single appendant 1 preserves. For Ring, the empty tape, 0 and 00
terminate without the pilot mark. The tapes 1, 01, 010, 110 and 1000
reach unmarked cycles. A silent witness may depend on the target
and the path. There are no edits during evolution.

## Verification

[TransitFilmAlarm.lean](../../../Rule30/TransitFilmAlarm.lean) proves
`Rule30.Transit.Film.Binary.noAlarm` and
`Rule30.Transit.Film.Hex.noAlarm`. The two `all` theorems give
pair coverage. The proof checks the periodic columns and all finite
masks inside Lean's kernel.

For an independent finite check run

```sh
python3 -m research transit_film --backend avx512
python3 -m unittest discover -s tests -p 'test_transit_film.py'
```

The replay uses the ordinary Rule 30 runner on the actual exterior
and floods the depth and phase graph directly. In the middle it
uses absolute sites and ordinary steps −1, 0, 1. It reports the
number of depths needed on each side and the final tick needed
in the middle. The indefinite recurrence arguments are in Lean.
