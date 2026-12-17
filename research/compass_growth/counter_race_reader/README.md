# Four stationary sites determine the division instructions

One finite reader now follows every pre-verdict instruction of the
[repeated division machine](../counter_race_division/README.md)
from sites **4, 5, 6 and 13**. The same initial row and physical
`0011` detector are used. The reader receives no counter values,
pass number, visit times, elapsed time or stopping bound. It does
not feed changes back into the CA.

The same rule handles all X and Y for each fixed program parameter P.
A label and a countdown in 0 through 289 suffice. The initial countdown
is 289. During a wait the reader ignores all cells. When the countdown
is zero, it looks at at most two sites, changes label and loads the
chosen delay minus one. The next visit comes exactly that many physical
steps after the current visit, counting the transition tick.

## Finite transition table

| Current instruction | Sites | Next label and delay in ticks |
|---|---|---|
| Compare X with P | 6, 13 | `00` continues after 286, `11` starts a pass after 157, a mismatch stops after 1 |
| First DEC Y of a pass | 5 | A zero flag of 1 parks at bonus after 12, otherwise residue 1 after 11 |
| DEC Y with residue r | 4, 5 | See below |
| INC X | none | Resume the drain at residue 0 after 10 |
| Refill DEC X | 5 | A zero flag of 1 restarts the pass after 143, otherwise INC Y after 1 |
| INC Y | none | Refill DEC X after 142 |

At the ordinary drain instruction a low site 5 selects a nonzero exit.
Residue 12 goes to INC X after one tick. Every other residue advances
after eleven ticks. A high site 5 selects the zero exit. Site 4 high
then parks at stop after twelve ticks. Site 4 low starts the refill
after **11·(26−r)** ticks.

This last delay follows from the actual geometry. If the drain starts
at index m and the amount is N = 13Q+r, its last visit is at m+N. The
first refill is at m+13(Q+2). Subtracting removes both m and Q. Each
index step takes 11 ticks.

## Exact decision

The reader parks at stop or bonus by tick
`289 + 286·(6X+4Y+2)`. Every earlier detector tick is clear. At stop
the stationary detector reports within 33 ticks. At bonus it remains
quiet forever and the actual source continues into unbounded growth.
The bound is proved using a strictly decreasing potential on the source
instructions. The implementation stops reading when the label parks.

With P = X = 1 and Y = 169 the reader follows 232 visits, parks at stop
at tick 5,617 and sees the detector report at 5,625. With Y = 26 it
parks at bonus at 2,174. All windows during the waiting intervals can
be replaced arbitrarily for the reader without altering these decisions.

The proof also relates a reader using computed local writes to this
smaller raw input. At the comparison, site 6 equals the next write at
7. At the probe, site 5 equals the complemented next write at 6. On
a zero exit site 4 equals the complemented next write at 5.

The reduction removes an externally supplied observation schedule.
The underlying lower field still represents all numeral prefixes.
The growth suffix is classified as permanently silent. Tracking its
individual growth instructions still uses the previous moving observer.

## Verification

Import `Rule30.CompassGrowthCounterRaceReaderRank`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader`.

| Result | Scope |
|---|---|
| `Timer.arrive`, `Timer.busy`, `Reduction.correct`, `Reduction.warmup` | Reusable conversion of bounded instruction delays into a one-tick control |
| `restart_delay`, `instruction` | Schedule cancellation, current branch, next PC and silence |
| `fixedSites`, `checkSites`, `mainSites`, `small` | Four raw cells, two per transition at most |
| `four`, `recognizes` | Agreement with the four-cell detector and ordinary source halting |
| `finite` | Parking bound, no early report and exact outcome |

```sh
lake build Rule30.CompassGrowthCounterRaceReaderRank
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_reader.py'
python3 -m research compass_growth_counter_race_reader 1 1 169
python3 -m research compass_growth_counter_race_reader 1 1 13 --trace
```

The Python `consume` function accepts only P and the stream of packed
four-bit words. `decode` generates those words from the full initial
row by evolving its changing support one tick at a time. It checks the
stationary detector separately. Tests compare every label change and
its date to the independently scheduled source replay.
