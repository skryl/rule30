# A stationary alarm on a recurring three-bit register

The [three-bit register](../grid_revisit/VISIT_THREE.md) increments
modulo eight every 98,304 ticks. A fixed piece of Rule 30 circuitry
now reports whether the **first** increment overflowed. Another setting
reports the high result bit. Both use the same stationary detector.
For either setting all eight inputs differ only at the three register
cells. The register continues even when the detector fires.

There is no need to compute the input's earlier evolution to prepare
this receiver. The [earlier scheduled return](METER_RETURN.md) used
that extra information to select a particular later visit.

## What changes at runtime

The three input cells are at 2109, 2111 and 2113, in order from high
to low. At tick five the corresponding outputs are at 2114, 2116 and
2118. Each output is reused as a register input on the next cycle.
The exterior is fixed, with a period-two checkerboard to the west and
a period-20 word to the east.

| Initial word | Tick 5 | Overflow mode | High mode |
|---|---|---|---|
| 000 | 001 | silent | silent |
| 001 | 010 | silent | silent |
| 010 | 011 | silent | silent |
| 011 | 100 | silent | fires |
| 100 | 101 | silent | fires |
| 101 | 110 | silent | fires |
| 110 | 111 | silent | fires |
| 111 | 000 | fires | silent |

Each mode also has a reversed polarity. The table assumes positive
polarity. Firing means one exact match to the fixed 193-bit
[stationary pattern](../../../Rule30/HiddenTileRegisterPatch.lean) at
sites −194 through −2. The match occurs at tick 13,719 in overflow mode
or 13,720 in high mode. Silence means absence at **every** tick.
Monitoring the detector only requires a local pattern match. The
reported times are predictions proved about the orbit.

## The return path

Number rays from the eastern edge of the register board, so ray
`r` is physical site `2146 + t − r` at tick `t`. The generating cells
of the three-bit machine occupy rays 0 through 37. The next 30 or 31
rays contain a fixed block. Bit zero of the integer goes at ray 38.

| Setting | Width | Positive block | Reversed block | Arrival at site 2108 |
|---|---:|---|---|---:|
| Overflow | 30 | `0x101e74d` | `0x2101e74d` | 29 |
| High bit | 31 | `0x58f974f9` | `0x18f974f9` | 30 |

For all eight inputs the westernmost pair of block rays has the
**same raw history** up to the arrival tick. This remains true even
under a diagnostic change of the high output at tick 5. As a result
one western preparation can feed the entire family. At arrival the
single cell at 2108 equals zero exactly when the selected test passes.
Every cell farther west has exactly the prescribed value at that tick,
so a different downstream operation can also be connected there.

```text
     west                       physical site 2108              east
       |                                 |                        |
       |     fixed receiver              |      three-bit increment
       |                                 |                 |
   stationary <-------------------- decision <---- block <-+ high
    pattern                                                |
                                                      next increment
```

The cause is testable. Flip only the generated high bit at 2114 after
tick five and leave every other cell unchanged. This reverses the
stationary decision on **every** input. It also changes all later
register operations to continue from the changed value. In overflow
mode the diagnostic reverses the signal even if the changed word is
nonzero. The overflow test uses the path to the result as well as
the result. It is not a zero test of an arbitrarily substituted word.
The ordinary runs use no interventions.

## Replay and verification

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.meter_overflow 7
python -m research.general.lamp_stop.meter_overflow 7 --flip
python -m research.general.lamp_stop.meter_overflow 3 --mode high
python -m unittest discover -s tests/python/general -p test_lamp_stop_meter_overflow.py
```

The first command with input 7 gives `111 → 000`, a match at tick
13,719 and later `000 → 001`. The separate diagnostic run gives no match
and later `100 → 101`. The simulator checks the raw pair history,
the delivery cell, every detector tick through 78 ticks after the
report date, and the next register cycle. Lean proves infinite
recurrence and absence outside the exact positive report.

* [OverflowCheck](../../../Rule30/LampStopMeterOverflowCheck.lean)
  checks both polarities, all eight words and both high-bit histories.
* [OverflowDrive](../../../Rule30/LampStopMeterOverflowDrive.lean)
  identifies the packed recurrence with Rule 30 on the physical row.
* [OverflowBoard](../../../Rule30/LampStopMeterOverflowBoard.lean)
  proves literal input independence. [OverflowPort](../../../Rule30/LampStopMeterOverflowPort.lean)
  proves the contact with any requested western continuation.
* [OverflowAlarm](../../../Rule30/LampStopMeterOverflowAlarm.lean)
  combines the detector and repeated register on one orbit.

Only the first increment has this stationary output. Detecting an
unknown later halt after unbounded computation remains open.
