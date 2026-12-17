# Scheduling the same command contacts by raw returns

The [Ribbon reader](../ribbon/README.md) can discard the logical
launch counter, stored queue spacing, supplied dates and clock
arithmetic. **The replacement waits for raw bits to match.** Its
only repetition counts after startup are 15, 16 and twice a fixed
appendant constant. It selects exactly the same physical site and
tick as Ribbon on every halting input.

This is still an **external observer**. It marks an increasing
number of moving sites, keeps bit profiles, compares them at each
tick and chooses the next group of sites. There is no Rule 30
construction of that comparator or its controller. The command
pair remains two adjacent cells, but timing it involves many
additional observations.

## Grow the marks

Use the same alternating initial patch as Ribbon. Follow the
position of its leftmost initial high, displaced right by one cell
per tick. Measure all depths west of that reference position.

Begin with no marks. At the next tick on which every marked
site is zero, add the nearest high at positive depth. Repeat.
The first such tick is 1, because the list is initially empty.

| Tick | New depth | Station |
| ---: | ---: | ---: |
| 1 | 1 | |
| 2 | 3 | 0 |
| 4 | 4 | |
| 8 | 6 | |
| 16 | 7 | 1 |
| 32 | 9 | |
| 64 | 15 | |
| 128 | 16 | 2 |

Only every third extension, beginning with the second, starts a
station. For a station record the new depth d and the list Q of
all older marks. The list P of the most recent station includes
its new mark and all older ones. Later reference to the most recent
station means the latest one that has **started**, including one
still calibrating.

### Copy a phase without counting ticks

From a station's start, wait for the next joint return of Q
excluding its newest mark. An empty list returns on the next tick.
At that moment capture Q. Track the site one cell east of d until
its first high, including that moment itself. Save the pattern of
positions in Q whose values differ between these two moments.

### Run a command

At the first change at site zero wait four ticks and arm station
zero. On every arm capture Q for this command and P for the most
recent station. Wait until the changed positions in Q relative to
this capture match the calibrated pattern. This includes an
immediate match. Read the adjacent pair starting at depth d.

| Pair | Command | P returns | Q returns |
| --- | --- | ---: | ---: |
| 01 or 11 | Empty, stop | — | — |
| 10 | Zero | 0 | 15 |
| 00 | One | 2K | 16 |

K is the octal encoding of the appendant from the current rule.
Count P returns to the values captured at arming. If the P count
is positive, recapture Q at the final P return. Count Q returns to
the resulting values. Arm the next command at the last Q return.
The two measurements can start at arming because neither profile
can return before the pair is read.

## Why these returns give the right intervals

For any capture tick, the first r marks return together after
exactly 2ʳ ticks. The earliest mark flips each tick. Once the first
r marks agree again, the next mark tests the parity of the number
of such returns. This doubles the period at every extension.

Write F = 8ⁱ for the command scale. Its station begins at 2F.
The calibration captures at 3F. Its saved pattern first reappears
relative to any multiple of F after exactly the same delay, strictly
less than 2F. This includes the arm tick, a multiple of F at least
5F. Q has period 2F.

For a live command with h remaining symbols including the current
one, let U = 8ⁱ⁺ʰ. The arm lies strictly between the start of the
station at U/4 and the next at 2U. Thus its P profile has period
U/2. A run of 2K returns contributes exactly K×U ticks. The zero
branch adds 30F and the one branch adds 32F. These constants account
for the next station's larger displacement from logical launch.
All dates in this paragraph are proof witnesses.

For input 1 with rule 0 the first contact is at tick 8 with raw
pair 00. The ten returns of P add 40 ticks and the sixteen returns
of Q add 32. The generated zero at tick 80 takes fifteen returns
of the new Q, reaching the final 01 at tick 320.

## Verification

```sh
python -m research track_chime_gauge
python -m unittest discover -s tests -p test_track_chime_gauge.py
lake build Rule30.TrackChimeFrostFlightGaugeResult
```

The [runner](../../../native/track_chime_gauge.cpp) receives only the finite patch,
table constants and replay limits before evolution. It shares
[scalar and AVX kernels](../../../native/track_chime_ribbon_kernel.hpp) with
Ribbon. The tick number serves logging and budget enforcement.
The [tests](../../../tests/python/track_chime/test_track_chime_gauge.py) compare raw contacts
with Ribbon on 45 jobs, check the initial joint returns against
full cones and follow a growing all-one queue through four commands.
The finite replay has 128 western sites, a 64-bit table format and
a tick budget. The Lean results have no such bounds.

* [Mask](../../../Rule30/TrackChimeFrostFlightGaugeMask.lean) and
  [Layer](../../../Rule30/TrackChimeFrostFlightGaugeLayer.lean) prove
  the exact return law and the measured positions.
* [Phase](../../../Rule30/TrackChimeFrostFlightGaugePhase.lean),
  [Learn](../../../Rule30/TrackChimeFrostFlightGaugeLearn.lean) and
  [Read](../../../Rule30/TrackChimeFrostFlightGaugeRead.lean) verify
  capturing a delay and reproducing the adjacent contact.
* [Recent](../../../Rule30/TrackChimeFrostFlightGaugeRecent.lean) and
  [Delay](../../../Rule30/TrackChimeFrostFlightGaugeDelay.lean) recover
  the current spacing by raw returns and verify both branches.
* [Walk](../../../Rule30/TrackChimeFrostFlightGaugeWalk.lean) and
  [Result](../../../Rule30/TrackChimeFrostFlightGaugeResult.lean)
  prove exact equality to Ribbon's selected report, uniqueness
  and equivalence to source halting, including for the
  [fixed interpreter](../../penta/overview/README.md).
