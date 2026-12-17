# Four stationary taps and two point walkers

The [running digit-sum machine](../counter_race_sum/README.md)
admits an online readout with **four stationary Rule 30 samples**.
It takes one transition per ordinary tick. On every valid input it
eventually certifies a stop or permanent detector silence.

The earlier readout inverted a finite suffix whose length could grow
without bound. Here a finite station sees only sites 4, 5, 6, 13 and
whether a scout is at the station. A second walker can meet the scout.
The two positions are external unbounded memory. Both walkers are blind
to the row, move by at most one site per tick and receive commands only
at the origin. They never modify the Rule 30 trajectory. The original
stationary detector still watches 0011 at sites −2 through 1 continuously.

## How the station times the X debits

Write A for the start tick of a Y drain, with y = 13q + s and
0 ≤ s < 13. Each group of 13 successful DEC Y instructions includes
one INC X. A first credit, if present, writes a one at site 6 at
A + 133. This arms the scout. It waits 153 ticks, then moves east by
five sites every sixteen ticks. At age u after the wait, its position is
ceil(5u/16). Later credits leave an already armed scout alone.

The cold Y-zero contact occurs at A + 11y. Its finite residue s
selects a further wait of 11(26 − s). At the first X test the time is
A + 286 + 143q. A scout still at home means no credit. Otherwise
the station releases the courier, which advances one site per tick.

After t ticks of pursuit the scout is at ceil(5(143q + t)/16).
This exceeds t until t = 65q, when **both are at 65q**. They turn
there and return together, travelling floor(5t/6) in t return ticks.
The trip home takes 78q ticks. Hence the station sees the scout
again exactly 143q ticks after the first X test.

The machine issues DEC X once every 143 ticks, with INC Y after
each success. Every positive debit finds the scout away. The zero
test finds it home and resets both walkers. The last X phase chooses
the actual correction of Y. A bounded saved delay brings the station
to the next Y drain. Neither walker is told q or the location at which
to turn. A stop can park the station even while a scout is still away.

## The exact guarantees

`Rule30.CompassGrowthCounterRaceChasePark` imports all fifteen
modules. The namespace ends in `Division.Store.Sum.Chase`.

* `speed`, `apart`, `meet`, `cycle` and `observes` give the local
  speed bound, first meeting and exact return.
* `same` identifies the debit bit with the full inverse-suffix
  readout on every canonical visit, including zero.
* `At.instruction` identifies every active transition with one ordinary
  source instruction. Its positive duration is at most 286 ticks.
  There is no other clock zero or detector hit before the next mark.
* `agreement` proves that if either system announces a stop,
  the first station stop precedes the first detector hit by exactly
  8, 22 or 33 ticks. The offsets correspond respectively to a hot
  Y contact, X below P and X above P.
* `At.smaller` proves a decreasing integer potential for the active
  part of the table. `finite` guarantees a first parked mark by
  289 + 286(X + 40Y + 2) ticks. The mark is stop exactly for a halting
  source run. The station never receives this bound. `correct`
  and `realizes` connect the same observer to the raw detector and
  ordinary source halting on the actual encoded row.

The bonus mark certifies a permanently silent growth tail.
The observer parks there. The separate source simulation in
`Sum.simulation` continues through every growing instruction.
The input still carries a finite sequence of prefix contacts. These
results concern this table family and supply no general compiler
for arbitrary two-counter programs.

## Replay

```sh
lake build Rule30.CompassGrowthCounterRaceChasePark
python3 -m research compass_growth_counter_race_chase 0 0 1575
python3 -m unittest discover -s tests -p test_compass_growth_counter_race_chase.py
```

For Y = 1575 the two positive transfers meet at (tick, distance)
(25900, 7865) and (37639, 585). They return at 35338 and 38341.
The station parks on bonus at tick 38914 after 2106 decisions.
For Y = 13 the station stops at 1184 and the detector fires at 1192.
The replay feeds four-bit words to the station. A separate monitor
checks the first detector pulse. The source table and both input
amounts enter the comparison only after the observer has parked.

The tests include an off-image diagnostic. With P = X = 0 and Y = 15,
flip site 6 at the INC X tick 579 and evolve the edited row normally.
The station visits the same labels on the same ticks through the
first DEC X at 875. The original takes the positive branch and the
edited run takes the zero branch, since the scout was never armed.
The edit also creates a raw pulse at 763, earlier than the original
1214. This distinguishes causality of the credit read from validity
of the whole edited encoding. The agreement theorem concerns the
unedited inputs.
