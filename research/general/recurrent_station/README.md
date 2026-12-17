# A moving register keeps affecting stationary cells

Pick **any two adjacent sites**, say 0 and 1. Start the
[register](../recurrent_range/README.md) in alternating mode.
At any visit flip the generated data bit in a comparison copy.
The two fixed sites will see consequences of this one change
arbitrarily late. The same holds when changing the mode of any of
the three register states. The unedited input pairs with different
modes or different alternating phases also remain distinguishable.

There is a limit to what this shows. Detecting a difference requires
comparing two runs. A halt alarm must work on a single run. On this
background **every fixed site sees both 0 and 1 infinitely often**,
and every adjacent pair sees `11` infinitely often. None of these
three events alone can distinguish a halt.

## What reaches the gate?

A site with current value A, eastern neighbor B and western neighbor
W becomes W XOR (A OR B). Its inputs from the center and east are
therefore fully described by `00`, `01` or `1*`. The asterisk means
that changing B alone has no effect. The
[signal theorem](../../../Rule30/RecurrentStationControl.lean)
distinguishes the two runs even after merging `10` and `11` in this
way.

If the three-valued readings at a station agree for D+1 consecutive
ticks, the original D sites immediately to the west must also
agree. To recover W, XOR the next value of A with the known OR.
Each repetition uses one fewer tick and reconstructs one more
column. Equivalently, a different stored bit D sites to the west
forces a different gate input within D ticks. This gives a proof
about raw gate inputs without installing any decoder on the row.

In the [replay](recurrent_station.py) the initial state is the
alternating state with data high. Change just one site at tick zero.

| Changed site | Interval checked at sites 0 and 1 | First difference in that interval | Original pair | Other pair |
| --- | --- | --- | --- | --- |
| Mode at 15,227 | 33,072 through 33,109 | 33,072 | 00 | 11 |
| Data at 21,558 | 46,800 through 46,842 | 46,802 | 10 | 00 |

For the data example, at visit 225 the two generated data values
differ at site −42. The theorem guarantees a disagreement at the
station within 42 ticks. Every later visit works too, with its own
distance bound. These checks illustrate the infinitely many
differences. Earlier differences can also occur.

## Restrictions on stationary alarms

The following results apply to **any** initial row with this western
background, even if the entire eastern side changes. This includes
the [eleven-cell startup](../recurrent_boot/README.md).

* [The moving boundary](../../../Rule30/RecurrentStation.lean) between
  the periodic western exterior and its transition sits at
  −272 − 6k at tick 13k. There the cell differs from the cell
  12,238 sites to its west. Farther west the comparison always
  agrees. This distinguishes any two turns, even between different
  rows. As soon as the later boundary lies west of the station,
  a finite observation there distinguishes their histories.
* [At most one stationary column](../../../Rule30/RecurrentStationPair.lean)
  can be eventually periodic. Suppose two such columns had w sites
  between them. Sample after both transients, stepping by a common
  multiple of their periods and 13. Their two future traces would
  be unchanged at every sample. The [capacity bound](../station_capacity/README.md)
  allows at most 2^w different histories to their west. The moving
  boundary supplies arbitrarily many.
* [Neither bit can disappear](../../../Rule30/RecurrentStationBits.lean)
  at a stationary site. A permanent zero would make the site to
  its east nondecreasing. A permanent one would force a permanent
  zero to its west. Either gives two eventually periodic columns.
  Every fall from one to zero requires a one immediately west of
  the falling bit, proving the claim about `11`.

These obstructions leave longer words, other tests on pairs and
other backgrounds open. No pulse is identified as a program halt.

```sh
python3 -m research recurrent_station
python3 -m research recurrent_station --mode
python3 -m research recurrent_station --site 21600 --visit 1
python3 -m unittest tests.python.general.test_recurrent_station
lake build Rule30.RecurrentStationBits Rule30.RecurrentStationControl
```
