# A generated sign controls a running counter

A selected next-letter mark from the eight-phase construction travels
through a [signed delay](spindle_axle_dial_meter_fold.md) and into a
[western accumulator](../../transit/west/README.md). The mark chooses
the direction of a four-state counter. The program supplies its starting
value separately. A single ordinary Rule 30 orbit supplies **all 256
Boolean functions** of the sign and the two current digits every four
ticks. Each function has a fixed address relative to the moving counter.

The same orbit also has arbitrarily many physical digits. Only two have
a proved signed instruction and an independent starting value. The proof
selects an indexed source configuration when building a row. It does
not yet turn the counter outputs into the next dynamically selected
source instruction or detect source halting.

## Reproduce it

Build `orbit_fast` and `hidden_tile_pin`. The examples choose initial count
three, with a miniature source and appendant `1` for a short demonstration.

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_counter 00000 1 3
python -m research.track.spool.spindle_axle_dial_meter_west_counter 00100 1 3
python -m research.track.spool.spindle_axle_dial_meter_west_counter 00100 1 3 --flip
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_counter
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west
```

| Input | Sign | Counts starting at tick 53,967 | Odd parity at ray 931, 4,000 ticks later |
|---|---:|---|---|
| 00000 | 0 | 3 2 1 0 3 2 1 0 | 0 1 1 0 0 1 1 0 |
| 00100 | 1 | 3 0 1 2 3 0 1 2 | 1 1 0 0 1 1 0 0 |
| 00100 with diagnostic edit | 0 | 3 2 1 0 3 2 1 0 | 0 1 1 0 0 1 1 0 |

The first two runs have no edits. The third reverses only the generated
mark at tick 55, site −25,375. It then lets ordinary Rule 30 run. The
starting digits still encode three. Only the sign changes among the three
inputs at the first evaluation. The diagnostic also works for every other
starting count. The tests sample all 256 outputs in both directions,
for all starting counts, before and after a single mark substitution.

The default loader assembles the full row with period 28 on its western
tail and zeros on its eastern tail. `--crop` speeds up small experiments by
retaining the exact cones of the requested samples. It omits remote
western data, so the cropped row has no guarantee after the last visit.
Use `--last 20` for 21 visits or `--table 0xe8` to display majority.

## What the physical computation does

A ray numbered j is the ordinary site j − t at tick t. In these
coordinates the local rule reads two rays to its west and itself.

    X[j,t+1] = X[j−2,t] XOR (X[j−1,t] OR X[j,t])

The source writes the selected bit B. A timed zero test delivers its
negation to ray 15 at a date n fixed by the format and lengths alone.
A NOT gate restores B. Six more instructions preserve that result and
prepare one of four starting counts. All four suffixes have the same
length. This is a two-bit choice of a fixed six-instruction sequence.
No initial cell stores the answer to the source test.

| Tick on the counter board | Ray or site | Physical event |
|---|---|---|
| n | 15 | The timed test delivers NOT B |
| n + 16 | 15 | The gate produces B |
| n + 112 | 15 | The last count-loading instruction finishes |
| T = n + 119 | 15 | A seven-tick exit restores the carrier phase |
| T + 268 + 4k | 44, 132 | Count down for B = 0 or hold two for B = 1 |
| T + 364 + 4k | 51, 178 | Signed count starting at the chosen value |
| T + 4,364 + 4k | 527 through 2,155 | All 256 truth-table outputs |

In the signed pair, Q at ray 51 is the low bit and D at ray 178 is
the high bit. At the next visit the bits are

    Q' = NOT Q
    D' = D XOR (Q = B)

Thus Q + 2D advances by +1 for B = 1 and by −1 for B = 0, modulo four.
The formula applies indefinitely, including after wraparound. The
high digit can keep changing while the same sign is retained.

Each truth-table number f from 0 through 255 uses bit index 4B + 2D + Q.
The cell at `rom.address(f)` holds that bit on the output date. B, D and
Q recur on rays 15, 178 and 51 at the same time. All outputs already
exist together. Using `--table` chooses what to display. A physical
selector connecting one of them to an arbitrary receiver is still open.

## How the proof removes dependence on unknown cells

When the last known cell is high, the OR discards the next unknown bit.
This extends the certified prefix one ray east in one tick. Otherwise
the known prefix keeps its width. The kernel computes these widths and
bits, first for the command pulses and then for the repeating boundary.
It certifies 2,141 consecutive rays for all eight sign and state
combinations. The short [address generator](spindle_axle_dial_meter_west_rom.py)
finds a site for each truth table. Lean checks both the entire prefix and
every chosen address.

A second exit, selectable with `spindle_axle_dial_meter_west`, uses
15 ticks. It can either duplicate the accumulator result indefinitely
on rays 15 and 22 or suppress the second copy. The signed counter uses
the seven-tick exit with a checked six-command suffix, which also
suppresses the second copy.

In the counting branch, a one-cell substitution on ray 44 chooses whether
ray 132 toggles between 200 and 204 ticks later. Reversing just the high
digit after settling leaves the low digit unchanged and the high digit
opposite at every later visit. These experiments test the physical
dependence. They supply no inputs during the ordinary computation.

## Unbounded digits and the outstanding control problem

Whichever sign wins, the low secondary channel leaves a permanent
disagreement with the period-28 carrier. The [return map](../../../Rule30/ZeroReturn.lean)
therefore produces infinitely many doublings. At depth i a raw digit
complements after 4·2^i ticks. A finite prefix of d such digits takes
all 2^d assignments in every sufficiently late block of 2^d samples
spaced four ticks apart. The first two doubling positions are exactly
44 and 132 on the low branch or 51 and 139 on the high branch.
Higher addresses are mathematical labels for rays on this same orbit.
The proof does not assign ordinary binary order or arbitrary writable
initial values to those higher digits.

This gives a source-controlled periodic calculation with further
unbounded storage dynamics. Universality still requires repeated
data-dependent decisions on newly produced source configurations.
A fixed sign driving an infinite number of counter updates does not
provide that loop.

## Lean entry points

* [Source](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestSource.lean)
  and [Command](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestCommand.lean)
  give the eight-rule projection, fixed exterior, preset and source intervention.
* [Motor](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestMotor.lean),
  [Carry](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestCarry.lean)
  and [Reuse](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestReuse.lean)
  cover conditional motion and the raw causal checks.
* [Tower](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestTower.lean)
  and [Locate](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestLocate.lean)
  derive the unbounded digits and first two positions.
* [Signed](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestSigned.lean),
  [Preset](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestPreset.lean)
  and [Load](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestLoad.lean)
  prove the two directions and all four starting values.
* [Panel](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestPanel.lean)
  and [Tables](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestTables.lean)
  verify the output sites and simultaneous truth tables.
