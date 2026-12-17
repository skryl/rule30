# Ten operations per transit of a 22-cell patch

The [22-cell patch](../seven_duet/README.md) on the period-15
background carries two literal inputs a and b. Place it at 106+15N,
for any N ≥ 0. On the ordinary Rule 30 orbit it performs N successive
transits, ending with an adjacent equality bit and a copy of a.
**The unprepared row uses the same 22 cells at every distance.** The
stationary detector checks 01 at sites 0 and 1 on every tick.

Each transit has ten linked operations. Every link has a local
diagnostic. Copy the ordinary row just before the operation, flip
only the indicated input cell, then resume Rule 30. The next
indicated cell reverses in every one of the four input contexts.

## Times and cells

For transit n from 0 through N−1 put T = 726+70n and c = 15(N−1−n).
Write u for the equality of a and b.

| Tick | Site | Ordinary value |
|---|---|---|
| T | c+30 | u |
| T+1 | c+29 | u |
| T+11 | c+24 | a AND NOT b |
| T+37 | c+19 | a OR NOT b |
| T+48 | c+15 | u |
| T+49 | c+16 | a |
| T+50 | c+17 | u |
| T+54 | c+16 | NOT a OR b |
| T+60 | c+18 | u |
| T+61 | c+17 | b |
| T+70 | c+15 | u |

The end of one transit is exactly the first cell of the next, at
the same physical time and position. The last transit ends at site
15 at tick 726+70N. The unprepared first report occurs at 784+70N,
763+70N, 770+70N or 882+70N in input order 00, 01, 10, 11.

These cells move. They describe the computation inside the row.
Only the stationary pair at 0 and 1 detects a report. The single-cell
diagnostics are separate experiments from ordinary snapshots. They
establish the effect of each input on its next output. They do not
assert that a single flip survives every subsequent operation.

## A generated control is used twice

At T+48 the three operands at c+15, c+17 and c+18 hold u, NOT b
and a AND NOT b. One Rule 30 tick produces two results in parallel.

* At c+16 an XOR recovers a from u and NOT b.
* At c+17 an OR of NOT b and a AND NOT b refreshes NOT b.

The next tick uses the refreshed control at c+17 to XOR a back
to u. At T+60 a third XOR of NOT a and u recovers b at c+17.
Each XOR and the OR are proved for **arbitrary replacements of
both operands** in the current row.

The OR can veto a change. Toggling c+17 at T+48 always reverses
the recovered a. The refreshed control also reverses unless the
other operand a AND NOT b is set. This exception occurs on the
ordinary 10 input in every transit.

A single edit at c+15 at T+48 has a longer verified effect.
Toggling this cell reverses the indicated values at T+49, T+50
and T+60. At T+61 it reverses the recovered b on inputs 00, 10
and 11. The 01 input suppresses the change. This experiment leaves
all later cells alone.

## Connection to the stationary selector

The [16 output programs](../seven_duet/README.md) preserve
every operation and diagnostic above. Choose any Boolean function
of a and b. On true it first reports at 775+70N. On false the
detector stays silent forever. This variant uses a left patch with
timing fixed from N. The unprepared transit needs only the
22-cell patch. The repeated operations use the same two inputs.
They do not establish an unrestricted supply of independent
instructions or an arbitrary cyclic tag simulation.

## Checks

```sh
python3 -m research compass_bell_aperture_seven_loop 47
python3 -m research compass_bell_aperture_seven_loop 4 --gate 6
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_loop.py'
```

The first command checks 470 links for each input pair, including
their single-cell diagnostics, the local truth tables and the
longer effect. The second uses XOR on the two final generated
cells. The replay tests the detector at every tick through the
first unprepared report or 80 ticks beyond the programmed read.
The proof covers all future ticks.

Import `Rule30.CompassBellApertureSevenCircuitGates` and open
`Rule30.Watched.Control.Seven.Edge.Duet.Loop`. Theorems `chain`,
`continuity` and `Interaction.effect` give all unprepared links
and their diagnostics. Theorems `installed` and `programmable`
give the same links with any output program. Apply `gates` and
`echo` to `window` or `preparedWindow` for the local computations
and the longer effect. Theorem `Gates.branch` verifies the veto.

## Actual cyclic tag instructions

The [periodic source](../seven_edge/README.md) is the same fixed
3384-phase program. For this input family, `Loop.source` gives a
finite replacement word through site 127+15N. `Loop.seedFlight`
proves it realizes the unprepared patch exactly.

At every one of the ten positions per transit, the data bit occurs
in a generated source frame. The proof continues the scan to the
corresponding **binary instruction with head bit one**. Its phase
selects the appendant for a data token bearing that bit. Zero and
one select distinct phases at a given clock time. The launch is
reached after at least as many source steps as the physical tick
and every earlier source step is unmarked.

Import `Rule30.CompassBellApertureSevenCircuitSource` for
`ScanHead.distinct`, `ScanHead.observe`, `Duet.Loop.command` and
`Duet.Loop.sourceMark` under `Rule30.Watched.Control.Seven.Edge`.
These statements concern the unprepared orbit. All four inputs in
this family eventually mark on that source. The separate programmed
output does not change the source table.
