# A generated sign controls the next operation

The [four-slot controller](spindle_axle_dial_meter_turn_quart.md)
running `1010` restores its own three data bits every eight visits.
The same eight visits operate on four more physical cells. All seven
inputs are independent, and every input uses the same clock. No
reset or additional signal is required.

## Read the row

At tick `t = 98,304 k`, read seven consecutive sites starting at `t+2`.

| Offset from t | Operand |
|---|---|
| 2, 3 | High and low bits of C, a two-bit counter |
| 4 | Sign B for the next signed operation |
| 5 | Gate G |
| 6, 7, 8 | High H, direction D, and low L of the first counter |

All other cells may remain identical between inputs. The supplied
board uses a fixed 20-site periodic tail from site 201 onward, and
arbitrary data west of site 2. The replay defaults to zeros there.

## What happens on each return

The four inputs H, D, L, G are restored. Write

    carry   = H XOR (D AND L)
    enabled = G XOR (D AND NOT L)
    B'      = B XOR carry

The operation on C is chosen by the same orbit. All arithmetic is
modulo four.

| Condition | New C |
|---|---|
| No carry | Subtract one if L AND (D OR G), otherwise add one |
| Carry with gate disabled | Negate C |
| Carry with gate enabled | Subtract one if B, otherwise add one |

With carry and enable set, the computed B replaces the old sign and
chooses the opposite operation on the next return. For example, run

    python -m research.track.spool.spindle_axle_dial_meter_turn_duet 1000110

| Tick | B | C | Next operation |
|---:|---:|---:|---|
| 0 | 0 | 2 | Add 1 |
| 98,304 | 1 | 3 | Subtract 1 |
| 196,608 | 0 | 2 | Add 1 |
| 294,912 | 1 | 3 | Subtract 1 |

A separate diagnostic adds `--flip-sign-at 1` to the command. It
edits only site 98,308 at tick 98,304, after the observation. The
next counter becomes 0 instead of 2. The default run is unedited.

## Evidence and limits

[DuetClock](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetClock.lean)
checks the packed return on 256 lanes in the Lean kernel, covering
both controller phases and all 128 inputs.
[DuetLaw](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetLaw.lean)
reduces eight visits to the arithmetic above.
[DuetRun](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetRun.lean)
shows the complete moving encoding returns for every k and for every
western continuation.
[DuetPins](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetPins.lean)
proves literal access, independence and the next return's use of the
generated sign. The [tests](../../../tests/python/track/test_track_spool_spindle_axle_dial_meter_turn_duet.py)
rebuild both packed constants and run all 128 ordinary boards through
their complete first return.

This seven-bit register is finite. It sends control to lower moving
offsets. No lower offset can affect a higher one in this frame.
Neither a general tag append nor a stationary halt detector follows
from this register.
