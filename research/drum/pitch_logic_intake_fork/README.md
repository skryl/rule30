# The phase selects a physical affine return path

A single high seed can now choose its own next receipt date.
With rear phase one, the **choose** card sends to outlet 5. With
phase zero it sends to outlet 8. The corresponding input arrives
at slot P + 9j + k, where j was the sending slot and k the outlet.
The phase changes at each high input, so the outlets alternate.

Only initial cell +15 changes between the two trajectories. Initial
cell +54 is high in both. The same commands cover both sets of
possible dates, and the background admits any eastern continuation
from +2,533. P is any fixed nonnegative integer.

## Two ordinary trajectories

For P = 1 the first few high inputs are as follows. The arrow labels
show which data lamp transmits the high.

    +15 = 0       0 ──8──▶ 9 ──5──▶ 87 ──8──▶ 792
    +15 = 1       0 ──5──▶ 6 ──8──▶ 63 ──5──▶ 573

Only the selected path is high. For example, at slot 6 the two
trajectories have the same commanded operation. The incoming bit is
zero in the first trajectory and one in the second. Both have the
same all-zero report stream.

Let X(i) be the physical input at slot i, Q(i) the rear, and D(j,k)
the data lamp. For every slot i and every k from 0 through 8 the
[raw sites](../pitch_logic_intake_relay/README.md) satisfy

    X(i) = 1 iff i = 0
                 or there exist j,k with D(j,k) = 1 and i = P + 9j + k
    Q(0) = initial cell +15
    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k = (5 if Q(i) else 8))

These are [nine-way choose cards](../pitch_logic_nine/README.md) with
side 2 and toggle enabled. Every interior pin is low. The law holds
on the unmodified orbit. In particular there is no external copy of
the measured lamp into the future input.

## What changes on a physical write

The two root contacts and both possible receipts are given below
for P = 1.

| Outlet | Lamp tick | Lamp site | Receiving slot | Front tick | Front site |
|---:|---:|---:|---:|---:|---:|
| 5 | 5,953 | −2,737 | 6 | 17,333 | −7,993 |
| 8 | 6,655 | −3,061 | 9 | 23,651 | −10,909 |

Set either candidate source lamp to v, after sampling its row.
The exact addressed input becomes v, even for an originally dark
outlet. This test holds for both root contacts and at every later
candidate on either path. For a source at slot j and outlet k the
receiving front is read 2,106(i−j) − 86 − 234k ticks after the write.

A write switches the remaining computation to one of the two
histories. The opposite branch changes too. For example, activating
outlet 5 at the root also suppresses the later outlet 8. This is
a **selection** between paths. It cannot send two independently
selected bits from the same root.

## How the schedule works

The root is followed by alternating candidate slots for the two
paths. At any positive depth the date for initial phase one precedes
the date for phase zero by at least three slots. The last date of
one depth precedes the first date of the next depth by at least two
slots. Five live command sequences cover the root and four possible
positions in the alternating cycle. On each sequence both histories
end in the appropriate hidden packet for the next candidate.
The [quiet slots](../pitch_logic_intake_delay/README.md) preserve that
packet while keeping the rear phase visible.

The infinite schedule reserves the union of both candidate lists
in advance. For a prescribed finite horizon, a separate row with
an ultimately periodic west suffices through that horizon. The
construction realizes phase-dependent routing of a single high.
Independent fan-out, unbounded storage and a stationary detector
remain open.

## Proof and replay

- [Fork](../../../Rule30/DrumPitchLogicIntakeFork.lean) and
  [ForkContact](../../../Rule30/DrumPitchLogicIntakeForkContact.lean)
  verify the five physical routes and their lamp contacts.
- [ForkSchedule](../../../Rule30/DrumPitchLogicIntakeForkSchedule.lean),
  [ForkDates](../../../Rule30/DrumPitchLogicIntakeForkDates.lean) and
  [ForkClock](../../../Rule30/DrumPitchLogicIntakeForkClock.lean) prove
  the slot ordering and the two histories at every candidate.
- [ForkOrbit](../../../Rule30/DrumPitchLogicIntakeForkOrbit.lean) and
  [ForkWire](../../../Rule30/DrumPitchLogicIntakeForkWire.lean) prove the
  raw receive law and single-cell control.
- [ForkLiteral](../../../Rule30/DrumPitchLogicIntakeForkLiteral.lean)
  provides Fork.literal and Fork.finite on the initial rows.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_fork
python -m research drum_pitch_logic_intake_fork --phase 0 --write 0 5 1
python -m research drum_pitch_logic_intake_fork --depth 2
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_fork.py -v
```

Depth counts returns per possible path. The finite replay reads
one exact cone per initial phase, including every command, register
packet, front, rear, interior pin and sampled lamp. Costs grow
quickly with depth.
