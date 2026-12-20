# A generated source bit changes a counter write

The [NOR gate](spindle_axle_dial_meter_turn.md) has another operating
mode. With site 9 clear, site 10 gives a raw enable input. The two data
inputs `x` and `y` still occupy sites 8 and 7. Their NOR at site 7 on
tick 1 can start any stationary Boolean program. The same row carries a
two-bit moving counter with a signed direction and an enable.

With the initial enable set, the first counter word contains the low
bit `x`, direction `NOT (x XOR y)` and high bit `x AND y`. These last
two bits are the complemented sum bit and the carry of a half-adder.

| x | y | Initial counter | Direction | First four ordinary writes |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | +1 | 1, 2, 3, 0 |
| 0 | 1 | 0 | −1 | 3, 2, 1, 0 |
| 1 | 0 | 1 | −1 | 0, 3, 2, 1 |
| 1 | 1 | 3 | +1 | 0, 1, 2, 3 |

The values wrap modulo four. With the initial enable clear the counter
holds and an odd value toggles its direction at each ordinary visit.

## The physical instruction

At visit `k`, set `t = 157 + 12,288 k` and `j = 163 + 12,288 k`.

```text
                j    j+1   j+2   j+3   j+4
t               hi   dir   lo     0    enable
t+1                              lo′
t+2                        hi′
```

The low write is `lo XOR enable`. The high write toggles exactly when
enabled and `lo = dir`. This is a complete signed update within two
Rule 30 ticks. If there is another visit, both written bits are its
actual inputs. Changing either physical write flips that bit at the
next visit. The two intervening delays are 12,287 and 12,286 ticks.

An incoming q2 pulse can switch the enable **before the final write**.
Both hold and signed-update outcomes use the same local circuit. No
software reader is used to select them.

## Replay

After building `orbit_fast` and `hidden_tile_pin`, run from the repository root.

```sh
python -m research.track.spool.spindle_axle_dial_meter_turn_pulse 0 0
python -m research.track.spool.spindle_axle_dial_meter_turn_pulse 1 0 --flip high --at 1
python -m research.track.spool.spindle_axle_dial_meter_turn_pulse 0 0 --source 00100
python -m research.track.spool.spindle_axle_dial_meter_turn_pulse 0 0 --source 00100 --flip source
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_turn_pulse
```

The first two commands use a short uniform train. The last example
uses two signed records driven by a generated eight-phase mark on a
small legal tape. At tick 56 the mark is at site 1,355,113. The
ordinary run and an intervention at just that cell have equal
counter values through the first 74 observations. The scheduled
write at the 74th observation differs.

| Tick | Value before write | Ordinary write | After changing the generated mark |
| --- | --- | --- | --- |
| 872,605 | 3 | 0 | 0 |
| 884,893 | 0 | 1 | 1 |
| 897,181 | 1 | 2 | 1 |

The runner displays the pre-edit value at the intervention tick. The
normal and diagnostic runs use the same initialization.

## What Lean checks

The prefix is `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulse`.

* `Pulse`, `Clock`, `Write` and `Cycle` check all 16 control and
  counter states over an entire 12,288-tick visit and both final
  payloads. The Python tests also regenerate the clock witness.
* `Input`, `Gate`, `Loop` and `Persist` prove the physical row,
  half-adder, stationary launch, each visit, both writes and
  single-cell interventions at the enable and the writes.
* `Stock`, `Program` and `Fixed` use the signed source. For the fixed
  eight-phase snapshot the next-letter bit 1 performs a signed
  update and permits its next reread. A 0 holds the existing counter.
* `Modify`, `Cause` and `Impact` certify the one-site intervention
  on the generated mark itself. The two outcomes have identical
  pre-write values, layout, control bits and scheduled test date.

The moving control is finite-state. The charge can be arbitrarily
large. The last write has no proved later poll, so this does not yet
give a repeatedly callable source instruction. The stationary program
consumes the initial NOR. It does not signal a cyclic-tag halt.
