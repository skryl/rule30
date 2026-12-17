# Listening on alternate turns while maintaining a moving clock

[Pendulum.measured](../../../Rule30/DoubleRelayBobbinTrackSevenPendulumRead.lean)
classifies **every start time** of the fixed test at site −884. Choose
two different phases a,b modulo 7. At each date 2,097,152 n, look at
site 17 after 13,577 more ticks. Retain the dates whose reading is one.
The detector matches at exactly j + 1,064,255 for each consecutive pair
i,j of retained dates with residues a,b respectively. Gaps of zero
readings can have any length. Both the 379-sample test and its dense
version work. The receiver automatically resets after each report.

The [slot](../../../Rule30/DoubleRelayBobbinTrackSevenPendulumSlot.lean) lasts
1,048,576 ticks. Seven slots form the repeating western program. The
eastern continuation from site 28 is arbitrary. The result always
concerns the receiver's own observed data. An external pulse source
requires a delivery proof. For example, `read` accepts an ordered
phase-preserving transport and `roles` allows stretching or compressing
each uninterrupted run of equal roles while retaining a representative.
In each case the transported highs must land on the 2,097,152 grid and
agree with the physical readings there. No condition is placed on
data in the intervening slots.

## Physical states

| Slot | Logical state | Label | Action |
|---|---|---|---|
| Even | 0 | 6 | Listen with no pending a |
| Even | 1 | 5 | Listen with a pending |
| Odd | 2 | 8 | Return to 0 |
| Odd | 3 | 9 | Return to 1 |
| Odd | 4 | 4 | Announce a match and return to 0 |

On an even slot a low preserves the pending flag, a high in phase a
sets it, and any other high clears it. A pending flag followed by a
high in phase b produces state 4. The [handoff](../../../Rule30/DoubleRelayBobbinTrackSevenPendulumRun.lean)
from state 3 reaches 1 for either physical bit even though label 9
opens the input gate. Only state 4 gives the detector word, starting
15,679 ticks into the odd slot. The [logic](../../../Rule30/DoubleRelayBobbinTrackSevenPendulumLogic.lean)
identifies the pending flag with the last high on the even slots.

At each slot boundary sites 11 and 20 both give the parity of the slot
number, including while reporting. Thus after seven slots the western
control is back at its starting phase and both sites have changed.
[Pendulum.active](../../../Rule30/DoubleRelayBobbinTrackSevenPendulumActive.lean)
proves `Cycle.Active x 7340032` for every armed row, even in the absence
of any high. This supplies the nonconstant register needed by the
moving clock independently of the input pulse sequence.

## Checks

Run `python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_seven_pendulum.py`
for all 42 phase pairs and exhaustive short histories. Set
`TRACK_PENDULUM_FULL=1` to include two unedited Rule 30 orbits.
`python3 -m research double_relay_bobbin_track_seven_pendulum --raw` prints the
same traces. Changing only initial site 40 switches the first admitted
bit. For a one, the physical labels at the first four boundaries are
6,9,5,9. The next even slot sees a low and keeps the pending flag.
The finite raw check only samples designated offsets. The all-time
claim comes from the Lean proof.
