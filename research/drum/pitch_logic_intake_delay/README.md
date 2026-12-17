# A physical affine return on the nine-way clock

On an ordinary Rule 30 orbit, one chain of receipts satisfies the
[nine-way](../pitch_logic_nine/README.md) return equation. It starts with a
[chosen Boolean function](../pitch_logic_intake_ternary/README.md) of three
independent initial cells. From a live slot j the last data lamp
controls the new front at **slot P + 9j + 8**. Its value also determines
the change to the rear phase. Every intervening pin and sampled lamp
is low.

P is any nonnegative integer. The initial phase r is a program choice.
Only sites +15, +54 and +92 vary with inputs a, c and d. The row from
+8,581 east is arbitrary. Write b = f(a,c,d).

## The raw equation

Let X(i) be the front bit of slot i, Q(i) its rear bit, D(j,k) its
data lamp and A(j,k) its report lamp. All four are physical cells.
For every slot i, and for k from 0 to 8,

    X(i) = 1  iff  (i = 0 and b = 1)
                    or there are j and k with D(j,k) = 1 and i = P + 9j + k
    Q(0) = r
    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k = 8)
    A(i,k) = X(i) AND (k = 0) AND NOT Q(i)

These are the observable equations of one fixed stop card, toggle
on, side 2. All 53 interior pins in every slot are low. There is no
intervention in this recurrence.

| Reading | Tick | Site |
|---|---:|---:|
| Front X(j) | 17,489 + 2,106j | −8,065 − 972j |
| Rear Q(j) | 17,489 + 2,106j | −8,062 − 972j |
| Data D(j,k) | 17,575 + 2,106j + 234k | −8,101 − 972j − 108k |
| Report A(j,k) | 17,614 + 2,106j + 234k | −8,119 − 972j − 108k |

For P = 1 the first eligible slots are 0, 9, 90 and 819. With b = 1
and r = 0, slots 0 and 90 report while slot 9 stays quiet on the
report stream. The second high report is at tick 207,154. With b = 0
all fronts and sampled lamps stay low on exactly the same schedule.

## A test of the causal return

For any eligible source j, set just D(j,8) to v, after sampling the
original row. Continue ordinary Rule 30. At the next eligible slot
i = P + 9j + 8, the front is v, the rear is Q(j) XOR v and the last
data lamp is v. This holds for both values of v, both phases and
either original front value. The front and rear are read 2,106(i−j)
− 1,958 ticks after the edit. The new data lamp appears exactly
2,106(i−j) ticks after it.

The matched readouts therefore have a single-site control test. The
comparison uses a separate orbit from the edited lamp row. The original
unmodified orbit still obeys the equation above.

## Where the data wait

A standard stop card keeps only the updated phase. Here the first 51
operations are identical, through the data lamp itself. Replacing the
last three operations with 7, 15, 1 keeps **both** data and phase in
one of four 20-cell packets. A wait slot uses operation 2 for all
54 blocks. The final quiet slot uses 49 copies of operation 2 followed
by 3, 2, 2, 10, 17. It restores the ordinary entry packet before the
scheduled receipt.

The hidden register retains its data under these commands while the
physical front stays low. Its phase is visible at the usual rear site
throughout the waiting slots. The same construction works on any
preselected sequence of eligible slots starting at 0 with at least
one quiet slot between them.

## Scope

The infinite chain uses a **nonperiodic command schedule** chosen from
P alone. Eligible slots become arbitrarily far apart. For any finite
horizon a separate initial row with an ultimately periodic west works
through that horizon. This construction carries one bit along one chain.
It does not handle multiple overlapping records, branching output,
arbitrary card streams or a stationary alarm.

## Proof and replay

The proofs are under `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay`.

- [Delay](../../../Rule30/DrumPitchLogicIntakeDelay.lean) checks the three slot
  programs, the hidden phase and all monitored pins and lamps.
- [DelayContact](../../../Rule30/DrumPitchLogicIntakeDelayContact.lean) checks the
  lamp at block 50 and the retained packet for both choices of its value.
- [DelaySchedule](../../../Rule30/DrumPitchLogicIntakeDelaySchedule.lean) proves
  repeated use with no bound on the number of intervening quiet slots.
- [DelayOrbit](../../../Rule30/DrumPitchLogicIntakeDelayOrbit.lean) supplies the
  three initial sites, physical coordinates, observations and periodic
  stock theorem for eventually periodic schedules.
- [DelayWire](../../../Rule30/DrumPitchLogicIntakeDelayWire.lean) proves
  `Carries` on raw rows at every allowed gap.
- [DelayAffine](../../../Rule30/DrumPitchLogicIntakeDelayAffine.lean) proves
  `Affine.literal` for the infinite schedule and `Affine.finite` for each
  prescribed finite horizon. `Affine.notPeriodic` concerns the schedule.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_delay
python -m research drum_pitch_logic_intake_delay --input 001 --count 3
python -m research drum_pitch_logic_intake_delay --input 000 --count 3 --write 0 1 --write 9 0
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_delay.py -v
```

The CLI uses the multiplexer c if a else d by default. It reads one
raw light cone, including every command, register packet, pin and
sampled lamp after the ternary gate. The diagnostic arguments set
specific source lamps. The count is the number of eligible receipts,
including slot 0. Costs rise quickly because the slot dates grow
exponentially.
