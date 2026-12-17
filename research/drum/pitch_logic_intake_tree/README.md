# A computed bit reaches a ternary tree of receivers

An ordinary Rule 30 orbit now sends the same computed bit through
all three outlets of a [nine-way triple card](../pitch_logic_nine/README.md).
Every receipt sends the bit to three more receivers. At depth n
there are **3ⁿ distinct addressed cells** carrying the original bit.
The western schedule is fixed before the three input bits are known.

Only initial cells +15, +54 and +92 vary. The starting signal b
is any Boolean function of those cells. The initial rear phase
is programmable. The row from +8,581 east is arbitrary.

## What reaches each receiver

Let X(i) be the input and Q(i) the phase at slot i. Write D(j,k)
for the data lamps and A(j,k) for the report lamps. All of these
are ordinary Rule 30 cells, with k from 0 through 8. For any
nonnegative offset P,

    X(i) = 1 iff (i = 0 and b = 1)
                 or there exist j,k with D(j,k) = 1 and i = P + 9j + k
    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k is 2, 5 or 8)
    A(i,k) = 0.

Every one of the 53 interior pins is low. The coordinates are
the same as in the [single-path delay](../pitch_logic_intake_delay/README.md).

| Reading | Tick | Site |
|---|---:|---:|
| Input X(j) | 17,489 + 2,106j | −8,065 − 972j |
| Phase Q(j) | 17,489 + 2,106j | −8,062 − 972j |
| Data D(j,k) | 17,575 + 2,106j + 234k | −8,101 − 972j − 108k |
| Report A(j,k) | 17,614 + 2,106j + 234k | −8,119 − 972j − 108k |

When P = 1 the first three layers are

    0
    3, 6, 9
    30, 33, 36, 57, 60, 63, 84, 87, 90.

With b = 1 all thirteen inputs are high. Slot 90 reads the cell
at tick 207,029 and site −95,545. With b = 0 every input is low
on exactly the same command schedule.

To enumerate one layer, take a string of n ternary digits. Starting
at slot 0, replace j by P + 9j + 2 + 3t at each digit t. Different
strings of equal length give different slots. The final digit is
recoverable from the residue modulo nine, and division by nine
recovers the previous slot. Lean proves this injectivity for every n.

## Testing the link at each source

Each of the three lamps is a physical control point. Set just
D(j,k) to v on a separate trajectory, for any addressed source
and k in {2, 5, 8}. At slot i = P + 9j + k the input and **all
three data lamps** are v. The receiving input is sampled
2,106(i−j) − 86 − 234k ticks after the edit.

These are copies of a single shared bit. A change at an early
outlet changes the later outlets in the same slot, and writes affect
all later active slots. For example, setting the middle root lamp
to one when b = 0 makes the last root lamp high and raises all
three children. The control test does not establish independently
addressable storage.

## Scheduling and limits

The first two emission blocks are followed by the same 17-operation
return to the next contact. The last emission leaves the shared bit
and the updated rear phase in a hidden 20-cell packet. The quiet
slots retain both until the next scheduled receipt. There is no
external insertion into a receiving slot.

The infinite schedule reserves the whole tree in advance. For each
prescribed finite horizon, an ultimately periodic western supply
suffices through that horizon. With the infinite schedule and b = 1
the moving input trace has unbounded gaps between highs and is
not eventually periodic. This concerns a moving reader and a
preprogrammed nonperiodic schedule. It gives no such conclusion
for a fixed cell on a periodic background.

## Proof and replay

- [TreeDates](../../../Rule30/DrumPitchLogicIntakeTreeDates.lean) defines
  the address set, proves distinctness within a layer and gives
  an explicit family of gaps.
- [Tree](../../../Rule30/DrumPitchLogicIntakeTree.lean) and
  [TreeContact](../../../Rule30/DrumPitchLogicIntakeTreeContact.lean)
  verify all three outlets and their writable contacts.
- [TreeSchedule](../../../Rule30/DrumPitchLogicIntakeTreeSchedule.lean) and
  [TreeOrbit](../../../Rule30/DrumPitchLogicIntakeTreeOrbit.lean) load a
  ternary gate and propagate its register indefinitely.
- [TreeWire](../../../Rule30/DrumPitchLogicIntakeTreeWire.lean) gives the
  control test on raw physical cells.
- [TreeLiteral](../../../Rule30/DrumPitchLogicIntakeTreeLiteral.lean)
  provides Tree.literal, Tree.finite, Tree.copies and Tree.notPeriodic.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_tree
python -m research drum_pitch_logic_intake_tree --input 001 --depth 2
python -m research drum_pitch_logic_intake_tree --input 000 --write 0 5 1
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_tree.py -v
```

The default table is the multiplexer c if a else d. The replay
checks one exact light cone per input. It reads every command,
register packet, pin, phase and lamp after the gate. The optional
write takes effect just after the source lamp is sampled. Depth
counts complete generations after the root and the slot numbers
grow exponentially.
