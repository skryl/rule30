# A stationary oscillator rearmed by generated Queue contacts

Observe **one cell at site −8713** on every tick. Save one
period of samples. A disagreement with the sample from 153004
ticks earlier is the alarm. Both the sensor and the complete
raw Queue window stay at fixed physical sites.

On the unmarked installation, the cell has **least period
153004**. The gate reads a zero, witnesses an empty launch,
rebuilds its entire original 232-cell input and repeats forever.
There is no terminal stage, horizon or limit on the number
of these physical renewals.

Import Rule30.HiddenTileAshCode. The namespace is
Rule30.HiddenTile.Ash.

## Autonomous comparison

Change just site 0 at tick 0 to one. A physical writer now
appends a one. The generated one is read on the marked launch
at tick 8733. A returning signal removes three highs from the
oscillator during that first turn. The same gate then resumes
its ordinary silent renewals.

| Tick | Event |
| ---: | --- |
| 8635 | Writer on site −7951 |
| 8733 | Generated mark on site −7858 |
| 13004, 13006, 13008 | The three missing highs on site −8713 |
| 153004 | First full return to the initial selector site |
| 166008, 166010, 166012 | The only disagreements with the previous period |

The comparison with the preceding period needs no initial
phase. Its first decision on this one-turn pulse occurs a
period after the first missing high.

[mechanism](../../../Rule30/HiddenTileAshCode.lean) gives the two rows
between common periodic exteriors and proves that a break occurs
exactly when some actual raw Queue job has a marked generated
launch. [signal](../../../Rule30/HiddenTileAshClock.lean) gives all the
disagreement times. In two separate tests, flip the occupied
writer or its generated child. Either single edit restores
**every sample** of the original silent oscillator, including
all future periods.

## The gate remains live indefinitely

On the unmarked row, pick any positive turn number k. Wait until
tick 153004k and flip just the selector on site 0. The complete
one window now develops at the usual address. Its generated
mark breaks the clock after exactly 13004 more ticks. A second
edit at the subsequent writer or child restores every sample
of the undisturbed oscillator. [idle_tests and wakes](../../../Rule30/HiddenTileAshWake.lean)
prove this for all k. These are diagnostic interventions. On the
two unedited rows the first mark is in turn zero or never arrives.

A second installation, selected with the hold option, keeps
the result of the generated launch instead of resetting. The
all-one case produces genuine generated marks on every turn.
Its column repeats a different waveform. Both steady inputs
now have the same period. The break test detects a change of
state. [repeated, copied and switched](../../../Rule30/HiddenTileAshHold.lean)
show that the generated bit becomes the next writer, the
232-cell windows agree, and a single veto of either occupied
contact on any later turn causes a break and switches every
later input to zero.

Each renewal starts a fresh singleton under the same two-phase
program (1, ε), with phase 1 marked. An empty launch is a
miss. Each new job starts again at phase zero. This is a
one-bit recurrent interface. Larger mutable queues and a
first positive response at an unplanned later turn on an
unedited orbit remain open.

## Physical loop

Each turn starts with the selector on site 0 and uses the
[Cedar](../cedar/README.md) preparation. At tick 8635 the
window occupies sites −7980 through −7749. On a zero, the
empty launch follows at tick 8641. On a one, the occupied
launch follows at 8733. Tick 12958 returns the result to
site −8688. Two more ticks form its complement with a high
neighbor on sites −8690 and −8689.

That guarded input starts one [eastbound countdown](../../two/five_rearm/README.md)
with one extra opening and 599 base-four digits. Operand 1
resets the bit and operand 0 keeps it. The countdown takes
140037 ticks, gaining 8697 physical sites. A seven-tick return
brings the bit back to site 0. The initial and recovered
western half-lines agree exactly.

The low column first sees a common preparation. The marker
selected by an occupied generated head reaches 23 places west
of its departure site on relative ticks 44, 46 and 48. The
other marker misses the column entirely. [synchronized](../../../Rule30/HiddenTileAshWave.lean)
tracks every other tick through the arithmetic return, for
arbitrary eastern material. The long shared interval on the
period-101 stock also [excludes every shorter oscillator period](../../../Rule30/HiddenTileAshLeast.lean).

The eastern exterior is blank beyond site 1. The western
preperiod plus period is bounded by 153004 + 2^306008.
[periodic and replay](../../../Rule30/HiddenTileAshCode.lean) supply the
existence result and finite-cone interpretation. The executable
generates the exact part of the western program required by
the chosen replay, without expanding that period bound.

## Independent replays

~~~sh
make hidden_tile_pin preload_fast orbit_fast
python3 -m research hidden_tile_ash 3
python3 -m research hidden_tile_ash 3 --selector 1
python3 -m research hidden_tile_ash 3 --wake 1
python3 -m research hidden_tile_ash 3 --wake 1 --veto 1 child
python3 -m research hidden_tile_ash 3 --hold --selector 1 --veto 1 writer
python3 -m unittest discover -s tests -p test_hidden_tile_ash.py
~~~

A three-turn cone uses 467727 cells and checks 459012 consecutive
sensor samples. In the wake test the dates
are absolute ticks. The first disagreement is 166008. The
return to silence gives three more disagreements beginning
at 319012. Both contact vetoes eliminate all six.
