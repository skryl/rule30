# Two writable arrival cells

**The two live bits of [Duplex](../pitch_duplex/README.md) now occupy
independent writable cells at every active receipt.** Change either
cell and the corresponding future transmissions change, leaving the
other lane intact. Change both and all four replacements work. The
same two cells at initialization encode the entire input.

In an unmodified orbit the two bits recirculate. A third cell shows
their NAND at every active visit after startup. The interventions are
separate diagnostic runs. No upstream device has yet been shown to
supply these edits on the same orbit, and the NAND is a readout.
This device stores two bits. An unbounded queue and an intrinsic
general halt detector remain open.

## What to watch

Fix R ≥ 2 and N ≥ 0. Each slot lasts D = 20R blocks. Block k starts
at tick 39k, with local origin at site −18k. The pin is one cell
left of that origin. Read its lamp eight ticks later at the same
site. On an active slot the slot's first block has three outputs.

| Local site | Meaning |
|---:|---|
| −1 | Selected bit |
| +2 | Other bit |
| +4 | NAND of both bits, initialized high before the first computation |

Set A at site −1 and B at site +2 at tick zero. The entire remaining
initial row is common to all four choices, with an ultimately periodic
western control and any eastern continuation from site +5 onward.
The [Pitch](../../penta/pitch/README.md) send at block k arrives at block D(k+N).
Two messages are sent before either arrives.

For R = 2 and N = 2 the two inputs and both lamps have these dates.
Throughout the table x denotes the physical site of the selected bit.

| Event | Block | Tick | Site x | Value at x | x+3 | x+5 |
|---|---:|---:|---:|---|---|---|
| Initial load | 0 | 0 | −1 | A | B | 1 |
| First lamp | 4 | 164 | −73 | A | | |
| Second load | 40 | 1560 | −721 | B | A | NAND |
| Second lamp | 49 | 1919 | −883 | B | | |
| A arrives | 240 | 9360 | −4321 | A | B | NAND |
| B arrives | 2040 | 79560 | −36721 | B | A | NAND |

At tick 9360, flip just site −4321 and resume the ordinary rule.
The next lamp for A, at tick 9524 and site −4393, now reads NOT A.
At tick 79560 the selected value B survives, the other cell reads
NOT A, and the status light reports NAND(NOT A, B). Flipping site
−4318 instead reverses B. Both changes together also work. The
earlier lamp edits at ticks 164 and 1919 independently reverse their
own later deliveries as in Duplex.

Every block's pin is low except possibly the first block of an
active slot. In each five-block group, the third lamp is low and
the fifth reports the selected bit in a live group. Both measured
lamps are low throughout quiet slots and in every closing group.
Other lamp positions are outside the protocol.

## Why the overwrite works

Each group consists of five blocks of three 13-tick commands. The
observation frame starts 17 ticks into the first command triple.
At the active pin there is a known prefix beginning at local site −28.
Depending on the existing status light, the proof uses 33 or 34
cells. Both possibilities accept every assignment to sites −1 and
+2. The next nine ticks preserve the unread commands. One further
13-tick turn returns to a common four-state encoding. All later
commands therefore see the new pair.

The proof uses exact bounds on one- and three-tick dependencies for
an arbitrary exterior. It composes those finite bounds by induction
for arbitrary slot counts. The slot policy can be any fixed sequence
of activations and orientation changes. A periodic tail of the policy
gives an ultimately periodic western input. The particular two-lane
calendar is the one from Duplex.

## Check the result

```sh
lake build Rule30.DrumPitchSocket
make orbit_fast preload_fast
python -m research drum_pitch_socket --pair 11
python -m unittest discover -s tests -p test_drum_pitch_socket.py -v
```

The runner samples exact light cones and uses the vector backend
when available. It compiles a finite prefix of the control for the
requested horizon. The default replay checks the unmodified run and
eight separate diagnostics through the second receipt.

The Lean namespace is `Rule30.DrumPitch.Carry.Duplex.Socket`.

- [Gate](../../../Rule30/DrumPitchSocketGate.lean) proves `Door.write` and
  `Door.release` for both old status values.
- [Tape](../../../Rule30/DrumPitchSocketTape.lean) proves `changedSites` and
  `exterior`. [Stock](../../../Rule30/DrumPitchSocketStock.lean) proves
  the periodic control.
- [Orbit](../../../Rule30/DrumPitchSocketOrbit.lean) proves `input`,
  `pinTrace` and `columns` for all slots.
- [Write](../../../Rule30/DrumPitchSocketWrite.lean) proves `onward`,
  `output`, `regenerate` and `reaction` at any active visit.
- [Trial](../../../Rule30/DrumPitchSocketTrial.lean) proves independent lamp
  intervention effects. [Socket](../../../Rule30/DrumPitchSocket.lean)
  specializes them to `exact`, `overlap` and `noEarlyRelease`.
