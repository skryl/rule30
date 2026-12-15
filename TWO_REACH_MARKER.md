# A comparison selects the next zero test

Import `Rule30.TwoReachMarker`. The namespace is
`Rule30.Two.Reach.Marker`.

A 12-label counter program has two entry points. In both modes a pair
of instructions tries to debit both counters. The early entry finishes
when the first zero is seen. The late entry drains the other counter
and finishes when the last zero is seen. Ties go to X. One physical
cell selects the entry.

| Entry | Completion pair | HALT at label 8 | Rejection at label 9 |
| --- | ---: | --- | --- |
| Early, label 0 | min(X,Y) + 1 | Y < X | X ≤ Y |
| Late, label 3 | max(X,Y) + 1 | X ≤ Y | Y < X |

The reject label loops forever. `Source.table` and `Source.exact_state`
give the program and both counter values at every pair.

## One row for every pair

`install false v x y` needs no horizon. It has an effective finite
patch between a period-12238 background on the left and zeros on the
right. The initial cell at site 7 is the only difference between the
two modes. At the 39-tick command clock the entire input consists of
rotations, except for a fixed header command at index 1 and two marks
at indices 5X + 4 and 5Y + 5. Each mark uses only its own operand.
`launch` identifies the literal physical command cells.

At pair n, sample tick 195n + 156 from base site −90n − 72.

* Offset 7 says the program has reached either exit.
* When offset 7 is high, offset 4 says the exit is HALT.
* `dense` recovers both counters and the actual label from the current
  row at every pair through the selected exit. Supply a scan width w
  with max(X,Y) < n + w. The decoder uses the packet and pending unary
  marks. It needs no absolute date, entry mode, operands or earlier row.

The dense inverse construction may mix earlier inputs within an
initial cell. The alternative `install true v x y` has disjoint
initial bands and a slower clock. `independent` proves that each
initial site uses at most one operand and `unary` gives positive
copies at prescribed positions. `observe` covers both clocks.

## Feedback

The handoff is a live packet. `Series.selects` connects the reply of
one job to the actual entry used for the next on one uninterrupted
orbit. Each job supplies X, Y and a width strictly larger than both.
There is no bound on how the widths grow. A packet edit at any handoff
changes the mode of every subsequent job. `Series.single` gives the
absolute intervention site. `Series.same` proves agreement of the new
orbit with the opposite run throughout the unread ray and all eight
packet sites at every subsequent command. `Series.steering`,
`Series.actual`, `Series.altered` and `Series.gap` identify the
release changes. On the dense clock the two release times differ by
195 × |X − Y| ticks.

The start of each job is fixed by the supplied widths. A release can
move within its job. An infinite sequence of independent jobs needs an
infinite input stream. The horizon-free single-job installation and
the continuing job stream have different support guarantees.

## Other physical endpoints

* `Panel.carry` maps a two-bit packet (u,v) to (u,v XOR (Y < X)).
  The two input bits remain recoverable given the operands. Changing
  the two mark positions instead gives a controlled five-cycle in
  `Panel.controls`. Each uses one mark per operand. `Panel.available`
  composes three such calls for an arbitrary conditional four-state
  update.
* `Engine.arrives` sends the result to a physical timing branch and
  the same subsequent adaptive tape in either case. Here the choice
  changes the actual time of contact with the continuation.
  `Engine.difference` gives the gap of 129280 ×
  `Adaptive.limit k (Adaptive.cells ds)` ticks. `Engine.independent`
  keeps initial sites separate on the slower layout.
* `Alarm.bounded` gives an all-tick stationary detector on a separate
  finite row. Its common deadline for budget n pairs is
  13 × 2049 × (3P + 110) + 4 where P is 5n + 4 on the dense clock or
  `Serial.position (5n+4)` on the separated clock. `Alarm.independent`
  proves sitewise separation on the latter for fixed n. For this one
  program, n = X + Y + 1 suffices for all computations, giving
  `recognizes` for unrestricted inputs.

This program decides a comparison. It supplies a live branch and a
reusable interface. It does not give a universal control table.

Run `python3 -m unittest discover -s tests -p test_two_reach_marker.py`.
The raw replay tests cover current-state decoding, altered modes at
every handoff of a four-job stream, both reusable gates and the
stationary alarm with a checked compact guard. The periodic-row replay
uses the optional `orbit_fast` and `preload_fast` executables.
