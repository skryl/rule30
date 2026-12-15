# One moving read head

The [two-walker receiver](COMPASS_GROWTH_COUNTER_RACE_CHASE.md) for
the [running digit-sum table](COMPASS_GROWTH_COUNTER_RACE_SUM.md)
can run with **one external position**. The station keeps four fixed
taps at sites 4, 5, 6 and 13. A head leaves site 5, reads one ordinary
Rule 30 cell every ten outward ticks, then returns without reading.
The station sees only whether it is home. It can arm or reset the head
only at home. The finite controller, including the countdown, matches
the two-walker receiver on every ordinary tick.

The extra position stores an unbounded distance outside Rule 30.
The head never writes. The raw four-cell detector operates on the same
unchanged trajectory. This replaces two blind positions with one
position and a moving one-bit read. The input still contains the list
of numeral-prefix contacts for this particular table.

## The moving sample is on the Y-zero ray

Let A be the start tick of a Y drain, y = 13q + s, 0 ≤ s < 13.
If y < 13 there is no INC X and no excursion. Otherwise the first
INC X writes at site 6 at A + 133, arming the head. At distance
d = 1, 2, ... it reads exactly one bit

```text
time    A + 132 + 10d
site    5 − d
wall    bit(108 + 389d)    with the fixed period-143 background
```

The head retains d modulo 143. It sees the expected wall for
d < y − 12. At d = y − 12 it sees the complement. The same bit is
the leftmost input in the cone of site 5 exactly d ticks later,
at the actual DEC Y visit A + 11(12 + d). The XOR with the expected
wall equals the later Y-zero bit. On any one-site replacement of the
moving sample, the same identity holds for the subsequent unedited
Rule 30 evolution from that row.

This gives a direct physical interpretation of the turn. It occurs
on the first Y-zero signal, while that signal is still moving toward
the stationary port. On a valid pass the head does not need to know y
and has no preinstalled X-empty marker to seek.

## Return and debit

The crossing distance D = y − 12 gives s = (D + 12) mod 13.
At the crossing, pause for 418 − 22s ticks. Then return one site
per twelve ticks. The total time from the first credit is

```text
(10D − 1) + (418 − 22s) + 12D = 153 + 286q.
```

The first X debit is 153 + 143q ticks after the credit. Subsequent
debits are 143 ticks apart. The head is away on the first q and
home on the next, exactly when X is empty. The station chooses the
correction using the two residues and resets the head. No second
outbound signal or direct inspection of the distance is required.

## Checked statements

The Lean namespace ends in `Division.Store.Sum.Solo`. Import
`Rule30.CompassGrowthCounterRaceSoloChoice`.

* `local_command`, `speed` and `locality` prove the command,
  motion and observation bounds. `launchBit` ties the first launch
  to the raw INC X site.
* `seen`, `projected` and `relay` identify the exact moving signal,
  its later Y bit and the one-site counterfactual.
* `track`, `exactTime`, `returns` and `same` give the full motion
  and identify each X test with the inverse-suffix read.
* `equal` gives equality of PC, finite storage and countdown with the
  two-walker receiver at all times. `agreement`, `realizes` and
  `finite` transfer first-pulse timing, ordinary two-counter halting
  and bounded parking to this observer.
* `visiting` and `choice` give a diagnostic for every positive
  d ≤ y − 12. Forcing a discrepancy at the moving sample sets the
  actual site-5 test d ticks later and retimes the free return to
  the X-zero schedule of 12 + d. The rest of this trip reads no
  further cells. This statement about the return is independent
  of the site-4 stop choice or the detector on a modified row.

## Replay

```sh
lake build Rule30.CompassGrowthCounterRaceSoloChoice
python3 compass_growth_counter_race_solo.py 0 0 1575
python3 -m unittest discover -s tests -p test_compass_growth_counter_race_solo.py
```

For Y = 1575 the two discoveries are at (tick, distance) (16208, 1563)
and (36723, 111). The corresponding Y tests are at 17771 and 36834.
There are 1674 moving one-bit samples, each checked against its later
DEC Y. The first parked mark is bonus at tick 38914.

For a diagnostic, start with P = X = 0 and Y = 136. Flip the single
cell at tick 1688 and site −106, under the moving head. The next Y-zero
contact is now at 1799. The station matches the Y = 123 instruction
sequence through its ninth successful X debit and the zero that
chooses seven borrows at 3306. The test records the complete common
sequence. This modified row is outside the encoding guarantee. In
particular a raw detector hit occurs at 1798. All first-pulse
equivalences above concern unedited encoded inputs.
