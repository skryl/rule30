# Drum Mirror with arbitrarily late delivery

Pick any nonnegative integer n. Lay down a common finite strip from
−919−456n to 195. The three data bits do not enter this preparation.
Everything outside the strip is arbitrary.

The [Drum Mirror](../mirror/README.md) write sites stay fixed. The user of the
wire sets one cell at each of (8, −1), (47, −19), (86, −37), in tick and
site order. Every other update follows Rule 30. After tick 86 the rest
of the run is entirely autonomous.

For input i = 0, 1, 2 let j = 10 + 8n + 3i. Read a single ordinary cell
at (39j, −1−18j). It is exactly input i. Thus the input and output both
move 18 sites west per block, and the output interval is three blocks.
This gives unbounded delay for a fixed capacity of three independent
bits. It still needs a source of the three writes. It does not give an
unbounded FIFO or a halt alarm.

## How it works

Each 13-tick turn moves a register six sites west. A 19-cell instruction
to the west of the register steers the update. The left-permutive rule
lets us prepare all these instructions at the beginning. A checked
shield on each one prevents the incoming data from changing unread
instructions. A write occurs after eight ticks on its turn, far enough
east that the last five ticks cannot bring the intervention into the
unread instruction area.

* The first 25 turns consume the writes and produce a 28-cell register.
  Eight different register values distinguish all eight incoming triples.
* The next 24n turns use the same command, 328965. Every eight turns the
  entire 28-cell register returns at a translated position, irrespective
  of cells to its east. At tick 325+104k the register starts at
  −157−48k, for every k from 0 to 3n. The strip can therefore store all
  three bits for any chosen number of these groups.
* A final sequence of 23 commands presents the original bits at a common
  offset six sites from the register base on turns 5, 14 and 23.

The extra western material depends on n. These are different finite
installations, each prepared before its input arrives. Extending the
wait does not require more external writes.

## Proof

1. [DrumMirrorRail](../../../Rule30/DrumMirrorRail.lean) lays down finite commands
   and proves a 13-tick turn correct even with the point assignment.
2. [DrumMirrorPass](../../../Rule30/DrumMirrorPass.lean) proves an inductive delay
   rule. It uses variable width bounds on the eastern continuation.
3. [DrumMirrorRegister](../../../Rule30/DrumMirrorRegister.lean) gives the actual
   commands and width certificates, checked by the Lean kernel.
4. [DrumMirrorDelay](../../../Rule30/DrumMirrorDelay.lean) proves distinctness,
   storage at every checkpoint, and the three positive deliveries.
5. [DrumMirrorPump](../../../Rule30/DrumMirrorPump.lean) gives the literal finite
   installation, write sites and translated register and read locations.
   The run in `register` and `receive` starts at tick 86, immediately
   after the final assignment.

## Replay

```sh
python -m research drum_mirror_pump 101 --n 12
python -m unittest discover -s tests -p test_drum_mirror_pump.py
```

For n = 12 the reads occur at (4134, −1909), (4251, −1963) and
(4368, −2017). The replay checks every command, all 37 register
checkpoints, and the three positive one-cell deliveries on one physical
trajectory. The tests cover all eight input words at n = 0, 1 and 3
and a scalar replay with different exterior tails.
