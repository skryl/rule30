# A recurring data lamp with a one-site return

Start with the [programmable three-input gate](../pitch_logic_intake_ternary/README.md).
Choose any Boolean function f. Set the initial bits at +15, +54 and +92
to a, c and d. Write b = f(a,c,d). On a single unmodified Rule 30 orbit
the following three sites all read b at every visit j = 0, 1, 2, … .

| Reading | Tick | Site |
|---|---:|---:|
| Front input | 17,489 + 3,666j | −8,065 − 1,692j |
| Last data lamp | 19,447 + 3,666j | −8,965 − 1,692j |
| Rear input | 19,595 + 3,666j | −9,034 − 1,692j |

A separate test establishes which cell controls the return. At any
one visit, **set just the data lamp to v** and let ordinary Rule 30
run from that edited row. The rear reads v 148 ticks later. Every later
front, data lamp and rear reads v. This holds both for deleting a high
and for inserting a high.

The eight input assignments share the same western program and the
same remaining cells. The east from +8,581 onward is arbitrary. The
west is ultimately periodic. No runtime intervention is used for the
ordinary recurrence. The one-site test is a separate comparison.

## Path through the register

The gate initializes the standard packet with (b, 0). Each visit uses
a 54-block nine-way card followed by a 40-block logic slot.

1. The card is `choose`, toggle on, side 2. With rear zero the data
   sample in group 8, at local block 50, reads the front bit. The next
   three blocks return the packet (0, b).
2. The logic slot reads (0, b) and moves the rear into the front,
   clearing the rear. The new packet is (b, 0), ready for another visit.

Each cycle advances 94 blocks. A block lasts 39 ticks and shifts 18
sites west, giving the increments in the table above. At the data
sample the card uses the existing writable socket. Writing v there
gives the packet (0, v) after the same three blocks. The copy then
returns (v, 0) with the whole unread western program intact. The
invariant can be used again after another write.

**Why the single-site test matters.** A side-0 card with the same
mode and toggle also repeats the value at a data lamp, 12 blocks
earlier. It gives the same front and rear readings on the ordinary
orbit. In raw negative-control runs, flipping that earlier lamp in
either direction left the returned packet unchanged. The one-site
control theorem here concerns side 2.

## Mixed programs

[Stage](../../../Rule30/DrumPitchLogicIntakeStage.lean) also permits an arbitrary
sequence of the following operations, with different durations.

| Operation | Blocks | Result from (front, rear) |
|---|---:|---|
| `Stage.logic R h update` | 20R | Any chosen two-bit state for each input pair |
| `Stage.nine card` | 54 | Front cleared, rear toggled if the front and toggle are both high |
| `Stage.receive save` | 52 | Rear becomes save(front, rear), front reads an actual eastern cell |

The last operation first uses 40 blocks to save a function and clear
the front, then uses the [12-block pickup](../pitch_logic_intake/README.md).
For an operation starting at block k its physical port is at tick
13 + 39(k + 40), site 9 − 18(k + 40). This is a reading of the existing
orbit. It need not be independent of earlier stages.

`Stage.append` retains the intermediate pins and all constituent
signals. [Mixed.ready and Mixed.observe](../../../Rule30/DrumPitchLogicIntakeMixed.lean)
start a mixed program from a chosen gate output and give its actual
physical state after any sequence of stages. `Mixed.periodic` handles
variable stage lengths and any eventually periodic sequence of stages.

## Proof and replay

The namespace is `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake`.

- [Echo.literal](../../../Rule30/DrumPitchLogicIntakeEcho.lean) gives the
  ordinary side-0 recurrence used for comparison.
- [Return.cardReturn and Return.write](../../../Rule30/DrumPitchLogicIntakeReturn.lean)
  prove the side-2 lamp transfer and restoration of the full invariant.
- [Return.literal](../../../Rule30/DrumPitchLogicIntakeReturnOrbit.lean) proves
  the physical observations and every one-site counterfactual on the
  same initial background. `Visit` specifies the ordinary orbit and
  `Response` specifies the run from the edited lamp row.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_return
python -m research drum_pitch_logic_intake_return --write 0 1 --write 1 0
python -m research drum_pitch_logic_intake_return --side 0 --write 0 1
python -m research drum_pitch_logic_intake_return --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_return.py -v
```

The default gate chooses c when a is true and d otherwise. Each
three-digit observation records front, lamp before the optional write,
then returned rear. For example, 001 means the old value was zero
and a diagnostic write set the returned rear to one. The exhaustive
command checks all 256 gates and all eight inputs on unmodified
orbits. The tests add both polarities, repeated writes, the earlier
lamp comparison, mixed stages and independent scalar and Python runs.
