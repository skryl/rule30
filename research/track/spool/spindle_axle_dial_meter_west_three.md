# A generated sign selects storage or comparison

An eight-rule source mark chooses how a running two-bit counter uses
a third cell. With sign zero the cell retains the previous result and
XORs in a new operand every three ticks. With sign one it reports
equality of the counter bits. All eight initial counts can be loaded
using the same geometry. The sign is generated later on that same
Rule 30 orbit.

## Read the live cells

Use `orbit_fast` and `hidden_tile_pin`. These small examples put the
selected mark on a five-bit source. The appendant is `1`. The much
larger fixed eight-rule program enters through the same Lean interface.

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_three 00000 1 --initial 2 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_three 00100 1 --initial 2 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_three 00000 1 --initial 2 --flip carry --crop
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_three
```

Omit `--crop` to include the entire finite patch between the two
periodic exteriors. The cropped version preserves the light cone
of every requested read. No reported bit is fed back by the replay.

| Experiment | Visit 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sign 0 | 2 | 5 | 0 | 3 | 6 | 1 | 4 | 7 | 2 |
| Sign 1 | 2 | 7 | 4 | 1 | 2 | 7 | 4 | 1 | 2 |
| Sign 0, flip generated carry operand | 4 | 7 | 2 | 5 | 0 | 3 | 6 | 1 | 4 |
| Sign 0, flip storage after visit 0 | 2 | 1 | 4 | 7 | 2 | 5 | 0 | 3 | 6 |

The last two rows are single-cell interventions in separate diagnostic
runs. The first two are ordinary autonomous orbits. A sample on an edit
tick is taken before the intervention.

A ray numbered j is the physical site j − t at tick t. For these inputs
the generated source mark is at tick 55, site −25375. Its negation
reaches ray 15 at n = 53484. Begin counting command visits at t = n + 1620.
The storage visits start at s = t + 4008. The same addresses recur
every three ticks.

| Ray | Starting tick | Live quantity |
|---:|---|---|
| 23 | t | Low digit Q |
| 79 | t | Mode B, equal to the source mark |
| 135 if B = 0, 129 if B = 1 | t | Upper digit U |
| 211 | s | Same U as 4,008 ticks earlier |
| 1720 | s | Storage or comparison H |

At each visit the next low digit is NOT Q. The upper digit toggles
exactly when Q equals B. These two updates form the first operation.
The updated pair then supplies another operand without reloading either
digit. At every storage visit the following rules hold.

* With B = 0, H becomes H XOR (Q OR U) at the next visit.
  The displayed number Q + 2U + 4H advances by 3 modulo 8.
* With B = 1, H equals Q XNOR U at this visit.
  Q + 2U advances by 1 modulo 4. H has no independent storage role.

Changing only the command's U cell when Q = B = 0 switches whether H
changes between the visits 4,008 and 4,011 ticks later. Changing H itself
has no effect on either lower digit. In storage mode its difference
persists **on every subsequent tick** on ray 1720. In comparison mode
the difference disappears within 4,008 ticks. The sign controls whether
that cell holds physical memory.

## Input, preparation and read costs

Write N for the length of the supplied source word, P for the appendant
length, d for 1 plus the number of trailing zeros in N's binary expansion,
and m for the positive unary delay scale. The executable projection
uses odd part of N congruent to 1 modulo 4 and an existing selected
lane. For ordinal j the selected lane is (2j + 1)·2^d. Each word symbol
chooses one eight-cell block in the source. No controller result is
computed to choose the western tape. Three preset bits select one of
eight fixed 1,218-pulse tapes. Tape lengths and clock dates do not
depend on data values.

For the [replay](spindle_axle_dial_meter_west_three.py) the exact
source lane pitch is 24d + 78(P + 1) + 8. The sign date follows the
integer formulas below. Here `//` means floor division.

```
T = 14*(d + (4-d)%12) + 48*(P+1) + 232
gap = 2*(3*T//5 + 3) + 1
A = T + 12*gap + 432 + 2*(1752 + 3456*m) + 1080
n = A + 216*(A//110 + 2) + 144
```

A period-36 west exterior is guaranteed at every site j ≤ −36(n + 1218).
The implementation includes an extra 2n western cells. The east
exterior is zero. Thus the finite patch occupies O(N(d + P) + m) cells,
and preparation by direct column inversion takes polynomial time.
With fixed appendant and scale the controller starts in O(log N)
ticks or less. Visit k is at tick n + 5628 + 3k and has three literal
data cells at fixed offsets. These bounds use the **already supplied
source word**. They do not include compiling a universal machine into
that word or externally computing a later source snapshot. The selected
ordinal is fixed at installation, so the short running time does not
imply a global scan or random access to N symbols.

## Proof status

The Lean namespace ends in `Beat.West.Three`.

* [Fixed.first and connected](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeFixed.lean)
  link one chosen next-letter forecast to this controller.
* [Live.actual and causal](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeSource.lean)
  distinguish the ordinary computation from a one-mark diagnostic.
* [Running.accumulate and compare](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeEight.lean)
  establish the digit laws for arbitrary visit numbers.
* [At.switch and written](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeSwitch.lean)
  establish the effects of changing the live sign or upper digit.
* [At.persistent and erased](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeReuse.lean)
  separate persistent memory from a combinational output.

This is a finite register with a live control and a repeated operation.
The third bit does not steer the lower digits. Updating the source,
selecting a new command from live storage, and proving a growing
read/write register remain open. A supplied snapshot for a later
source step requires another row. No intrinsic halt signal or
universality result follows from this circuit alone.
