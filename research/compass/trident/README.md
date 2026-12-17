# Three origin walkers for one strict record

A Queue reader needs only the following signals from each lane.

* One adjacent pair of Rule 30 cells, moving left or right by one site per tick.
* Three walkers, each able to test arrival at a fixed origin.

The same three walkers keep moving through arbitrarily many failed
attempts. They never test whether they meet one another. Setup and
writes still use one shared timing walker. Thus **two pairs and seven
origin walkers** suffice for every program and tape, saving two walkers
and all pairwise comparisons from [Trestle](../trestle/README.md).

All velocities have magnitude at most one. The two lanes share
instantaneous finite control for a fixed program. Their positions can
separate without bound and store unbounded information. This is an
external observer. Rule 30 supplies the entire unedited trajectory.
It remains open to expose a fixed local halt signal in the trajectory
itself.

## One search

Call the three roles $X,Y,Z$. Use half-sites, storing a finite remainder
bit on each walker. Test for the origin only with zero remainder.
During the first $P$ ticks move $X$ by one half-site per tick, leaving
$Y,Z$ at zero. Start in low mode with shade one. Double the shade
modulo seven whenever specified below. A swap only exchanges roles.

Go west one site per tick while the pair reads `01`. On each such
tick move $X$ by −1 and $Y$ by +1 in low mode or +2 in high mode.
If $X$ arrives at the origin, exchange $X,Y$, switch to high mode
and double the shade. At the first pair other than `01`, select
the left cell for `11` and the right cell otherwise.

Now go east one site per tick. Use these walker velocities in half-sites.

| Part of flight | $X$ | $Y$ | $Z$ on first flight | $Z$ on further flights |
| --- | ---: | ---: | ---: | ---: |
| Until $X$ arrives | −1 | 0 low, +1 high | +1 | +2 |
| Until $Y$ arrives | +1 | −1 | 0 | +1 |

1. On $X$'s arrival, switch to low mode and set one clear bit.
   Clear it on each high reading of the selected cell from this
   instant until $Y$ arrives.
2. At $Y$'s arrival include its endpoint sample only for the left
   selection. Rotate the roles to $(Z,X,Y)$. Double the shade if
   this was a further flight.
3. If the bit is clear of high readings, report the shade and end
   the search. Otherwise take a further flight on the same rays.

A shade of one reads a positive symbol. After two, repeat the search.
Then one reads a negative symbol and four reads empty. On a fresh
search the pair can go west immediately. The front lane follows its
rays with all three walkers stationary during setup and writes.
The rear lane takes over the timing cycle after its empty read.
[ForwardLocal](../../forward/local/README.md) gives the header and shared walker
instructions.

## Why the new turns work

For the proof let $L$ be the stored power times the strobe period
and $h$ the total west steps taken so far. At a search boundary the
half-site positions are $(L-h,h,0)$ with $0\le h<L$. During the west
approach the low and high representations are respectively

$$
(L-h,h,0), \qquad (L-h,2h-L,0).
$$

When $h=L$, the first two entries are $0,L$ in either representation.
Swapping them gives the high representation at doubled scale. This
works at every crossing. The lag is strictly less than the duration
of the true next record, so no required test is skipped.

It takes $L-h$ east steps for $X$ to return. In high mode $Y$ moves
by $L-h$ during these steps and arrives at $(2h-L)+(L-h)=h$.
In low mode it was there already. Thus exactly the last $h$ ticks
of each flight test the selected cell, plus the endpoint if needed.
This is the clearance window in the [local proof](../../../Rule30/ForwardLocalWindow.lean).

At the end of the first flight the positions are $(h,0,L-h)$.
After a further flight they are $(h,0,2(L-h)+h)$. Rotation restores
the low representation with the required new scale. All tests,
including the failed flights, have the same timing as in Trestle.

## Verification

Import [CompassTridentAlarm](../../../Rule30/CompassTridentAlarm.lean) in
namespace `Rule30.Rotor.Front.Pair.Compass.Trident`.

* [Drive](../../../Rule30/CompassTridentDrive.lean),
  [Seek](../../../Rule30/CompassTridentSeek.lean) and
  [Flight](../../../Rule30/CompassTridentFlight.lean) prove the speed,
  first-return and variable-window laws.
* [Run](../../../Rule30/CompassTridentRun.lean) and
  [Exact](../../../Rule30/CompassTridentExact.lean) give both directions of
  the single-search refinement even on arbitrary input rows. The
  two natural indices of `Run` label the west and east steps in the
  proof. Neither index enters a controller guard.
* [Lane](../../../Rule30/CompassTridentLane.lean),
  [Prime](../../../Rule30/CompassTridentPrime.lean),
  [Beat](../../../Rule30/CompassTridentBeat.lean) and
  [Command](../../../Rule30/CompassTridentCommand.lean) transfer the reads,
  steering and writes. The final `equiv`, `ordinary` and `marked`
  theorems give exact observer and halting equivalences.

~~~sh
lake build Rule30.CompassTridentAlarm
make orbit_fast
python3 -m unittest discover -s tests -p test_compass_trident.py
python3 -m research compass_trident --verify
python3 -m research compass_trident --rules 1,0 --word 1 --events 4 --mark 1 --verify
~~~

The last example reads one, appends one, reads the generated one
at the marked slot, appends zero and reads the generated zero
before reaching empty. It logs the whole run to check 6,287,407
pair samples against an independent AVX-512 replay. The log and
position diagnostics are excluded from sensor decisions.

| Slot | Symbol | Report tick | Write complete |
| ---: | --- | ---: | ---: |
| 0 | One | 35,081 | 276,745 |
| 1 | One | 293,135 | 2,193,679 |
| 0 | Zero | 2,357,522 | 2,357,522 |
| 1 | Empty | 3,143,956 | 3,143,956 |
