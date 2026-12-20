# A signed controller and a stationary alarm on one Rule 30 line

A five-bit input drives both the [moving register](spindle_axle_dial_meter_turn_duet.md)
and a signal traveling west. The latter writes a Boolean value, transfers
it to a stationary register and tests it repeatedly. On a three-bit
subfamily the fixed detector reports exactly when the moving controller
visits a specified state. **This is a parallel prediction for a finite
controller.** The first eight ticks compute the prediction. No alarm
packet returns from a later visit of the moving controller.

## Reproduce the first report

    python -m research.track.spool.spindle_axle_dial_meter_turn_duet_fork 000 001 100 111
    python -m research.track.spool.spindle_axle_dial_meter_turn_duet_fork 001 --flip 8
    python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_turn_duet_fork

The three characters are B, G and H. D and L are both high, and C starts
at two. The computation itself runs on unmodified Rule 30. The second
command is a separate intervention.

| B G H | Bit written at tick 8 | Stationary register | Eastern counter on visit 3 | First alarm |
|---|---:|---:|---:|---:|
| 000 | 1 | 0 | 2 | Never |
| 001 | 0 | 1 | 3 | 294,915 |
| 100 | 0 | 1 | 2 | 294,915 |
| 111 | 1 | 0 | 3 | Never |

With B initially low, the physical test is whether C ever reaches 3.
With B initially high, it is whether the pair (B, C) ever reaches (0, 2).
These two cases select different tests. All eight inputs share the
same detector and program.

## What happens in space and time

For the aligned circuit the moving counter starts at site 97. Its seven
initial bits are 1, 0, B, G, H, D, L. Only B, G and H vary in the table.
The more general gate accepts all five bits independently.

    F = if G OR H then NOT B
        else if L then B
        else NOT D AND NOT B

At tick 8 site 97 holds NOT F. At tick 14 site 91 holds F. Every two
ticks the next western branch inverts the sign. A branch at site q
carrying d simultaneously makes the following writes.

| Age | Site | Raw value |
|---:|---|---|
| 1 | q − 1 | d |
| 1 | q | 1 |
| 1 | q + 1 | NOT d |
| 1 | q + 2 | 0 |
| 2 | q − 2 | NOT d |
| 2 | q + 1 | d |

The new NOT d at age one decides whether the high target stays high
or toggles at age two. The other NOT d at age two supplies the next
western branch. With blank space to the west this continues forever.
The stationary version installs a receiver, so the sign runs only to
the chosen contact. The western sign at branch 42 reaches site 7 at
tick 98. A fixed sequence loads it at site −19 at tick 195.

The eastern controller visits a new value every 98,304 ticks. In the
stationary controller, instruction n occupies 288 ticks. Execute READ
when n modulo 4,096 equals 1,023 and HOLD otherwise. The fixed 28-cell
detector starts at site −36. Its only possible reports are

    t = 294,915 + 1,179,648 j
      = 98,304 (3 + 12 j) + 3

for nonnegative j. For successful inputs it reports every one of these
times. For all other inputs it stays silent forever. The periodic
sampling does not change the eastern execution.

## Causation and scope

A single edit at any tick t from 8 through 98 inclusive, at site
105 − t, reverses every report and leaves every eastern visit exactly
unchanged. This distinguishes the western computation of F from a
readout of the moving controller. A general tag run can require an
unbounded amount of time before the reason to halt exists. This
construction does not yet provide that coupling.

The clock and the detector are fixed across inputs. The eastern
background has period 20. The infinite stationary program has a common
eventually periodic western background. The replay takes an exact
finite cone through tick 294,915, checks the detector every tick and
extracts the first three eastern returns. It reconstructs the common
command stock with two packed time columns before using the fast
orbit runner. The infinite-time claims use the Lean proof.

## Proof map

All the Duet modules below have prefix
`Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuet`.

* [TrailSlots](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetTrailSlots.lean)
  and [TrailReturn](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetTrailReturn.lean)
  check a separate unmounted family. Every moving offset at or below 8
  sees both freshly written controls used on its next neighbor, with
  arbitrarily many repetitions. Their return bound depends on the
  offset.
* [Fork](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetFork.lean),
  ForkRun, ForkInput and
  [ForkGate](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkGate.lean)
  cover the westward two-tick split and the 32 gate inputs. Only the
  first nine bits after the initial blank half-line are required.
* ForkShift and [ForkFlag](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkFlag.lean)
  identify the four-visit arithmetic and the states predicted by F.
* [ContactForkRun](../../../Rule30/LampStopBorrowToggleContactForkRun.lean)
  prepares the common western receiver. [ForkLink](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkLink.lean)
  proves that both computations coexist for every input and every flight length.
* [ForkWatch](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkWatch.lean)
  proves the exact all-time detector result. [ForkEdit](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkEdit.lean)
  proves the separate intervention using
  [ContactForkRay](../../../Rule30/LampStopBorrowToggleContactForkRay.lean).
