# A generated delay clocks a growing register

A finite patch between two blank tails first runs a [two-bit
program](CELL.md). Let s be its actual returned state, 0 through 3.
The next word w supplies h literal ones. Start a counter at any
nonnegative A. The final pulse reaches it after d = h + s beats
and selects a gate on the low digits. The count at that event is
**A + h + s**. Distinct counts give distinct counter records even
when they exceed four.

The ordinary run has no interventions. The installer uses the
instructions, A and individual bits of w. It never evaluates the
program or counts the ones to decide how much time to allocate.
Only the two initial cells at 6 and 7 change across the four inputs.

## One run

~~~sh
make orbit_fast preload_fast
python -m research.general.grid_revisit.grid_revisit_odometer 1100011 --count 8 --job 01230/0/1
python -m research.general.grid_revisit.grid_revisit_odometer 1100011 --count 8 --job 01230/0/1 --override
python -m unittest discover -s tests/python/general -p test_grid_revisit_odometer.py -v
lake build Rule30.GridRevisitOdometerRead Rule30.GridRevisitOdometerRelay
~~~

The first job increments 00 to 01. The word has four ones, so the
counter advances five times. The [replay](grid_revisit_odometer.py)
checks its entire visible record at each beat against a separately
evolved idle reference. It also checks the physical low digits,
the arriving pair and the actual gate output.

| Count | Pair | Gate | Gate tick | Gate site |
| ---: | :---: | :---: | ---: | ---: |
| 8 | 11 | 1 | 89,832 | −1,761 |
| 9 | 11 | 1 | 89,849 | −1,744 |
| 10 | 11 | 0 | 89,866 | −1,727 |
| 11 | 11 | 1 | 89,883 | −1,710 |
| 12 | 11 | 0 | 89,900 | −1,693 |
| 13 | 00 | 1 | 89,917 | −1,676 |

In a diagnostic copy, `--override` changes just the first cell of
the final pair at tick 89,914, site −1,674. The gate then writes 0
instead of 1 three ticks later. All preceding observations agree.

## Coordinates and release

The [installation](../../../Rule30/GridRevisitOdometerBoard.lean)
runs the prefix for E ticks. Put T = E + 1,425 + 714·length(w)
and J = −970 − 114·length(w). Ray i at elapsed tick t reads site
J + t + i at absolute tick T + t. For beat k from 0 through d let
H, M, L be the three low bits of A+k, most significant first.

* At t = 17k the counter record is present. It uses the same
  moving coordinates at every beat.
* At 17k+7 the cells on rays −5, −4 and −3 hold H, M and ¬L.
* At 17k+9 the pair on rays 0 and 1 is 11 before arrival and 00
  on the arrival beat.
* At 17k+12 the output on ray −5 is
  `¬(H XOR (M AND ¬L))` before arrival and
  `¬(H XOR (L AND ¬M))` on arrival.

The [low-digit proof](../../../Rule30/GridRevisitOdometerLow.lean)
checks the 17 updates on all eight possible values.
[The gate proof](../../../Rule30/GridRevisitOdometerGate.lean)
also shows the one-cell override affects the answer exactly when
M and L differ. An [alternative pulse](../../../Rule30/GridRevisitOdometerRelay.lean)
with the 197 Relay prefixes drives the same gate if presented to the
same five low rays.

## Higher digits and scope

[The reference counter](../../../Rule30/GridRevisitOdometer.lean)
has zeros to the west and the period-17 clock to the east. Its
leftmost one moves 34 rays west per beat. Read the finite record
from the actual meter's ray −34·(A + length(w) + 4) through ray −1.
It includes all the nonzero western reference cells through arrival.
The rightmost changed ray after 2^i beats flips at intervals of 2^i
beats. Those rays, the taps, are distinct for every i.

[The physical read proof](../../../Rule30/GridRevisitOdometerRead.lean)
guarantees that if d ≥ 2^m, every m-bit pattern occurs on the first m
taps before contact. Given two lower taps and one higher tap within
that window, some settings of the other lower bits make the higher
write an AND-controlled toggle up to polarity. Choosing the beat
that displays one of those settings requires an external observer.

The final pulse does physically switch the three-bit gate. The moving
readout is separate from a stationary all-ticks detector. The proof
gives a family of arbitrarily long finite counting intervals with
one release. It leaves open reusing the whole count for another
instruction without preallocating a new interval or choosing a date
from outside.

## What survives release

The counter can retain arbitrarily many independent input bits after
the counting clock has been disturbed. Fix the same program, word w
and state s. To store m bits, take A = 2^m + a with 0 ≤ a < 2^m.
The leading one guarantees room for every tap through number m−1.
On *every* elapsed tick, including arbitrarily late ticks after
release, the first m taps give a permutation of all 2^m words as a
varies. Which permutation can change with time. This does not promise
a fixed decoder for the original numeric count.

[Retention](../../../Rule30/GridRevisitOdometerRetention.lean) first
shows that changing A by 2^i has its rightmost difference at tap i.
In moving coordinates each update is the old bit XOR the OR of its
two eastern neighbors. The rightmost difference therefore persists.
For any a < b, take k to be the number of trailing zeroes of b−a.
An odd chain of 2^k steps leaves tap k opposite on those two rows
forever and every ray farther east equal.

The running automaton uses the retained information. Each updated
bit on ray j−1 receives a toggle whenever either j or j+1 is high.
If the two rows have their rightmost difference at j, the commands
differ precisely when j+1 is low. A high on the easternmost ray
R = 8 + T − J forces such a low in every interval from t through
t + R − j − 1. The [local rule proof](../../../Rule30/GridRevisitOdometerUse.lean)
gives the bound. The [all-pairs theorem](../../../Rule30/GridRevisitOdometerCommands.lean)
applies it to **two unedited runs** for every pair of stored words.
A separate diagnostic changes only the gate output on ray −5 at
release. The commands on −6 differ at arbitrarily late times.

~~~sh
lake build Rule30.GridRevisitOdometerCommands
python -m research.general.grid_revisit.grid_revisit_retention 1010 --initial 1 --bits 6 --offset 10000
python -m unittest discover -s tests/python/general -p test_grid_revisit_retention.py -v
~~~

The [replay](grid_revisit_retention.py) starts watching at absolute
tick 14,344, ten thousand ticks after the gate. The rays −3, −4, −5,
−11, −12 and −15 carry all 64 possible words over 64 installations.
The first three updates of the neighboring cells already separate
all 2,016 pairs. These are moving receivers. A controller that routes
their outputs into another instruction or a fixed halt detector
remains open.
