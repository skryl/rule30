# An active Tern return on one Rule 30 orbit

A [Tern](../../penta/tern/README.md) lamp can physically drive the next Tern input
while the five-phase packet continues to follow its local table. One
untouched orbit repeats the following two transitions indefinitely.

| Current phase | Pin | Lamp at tick 8 | Next phase | Next pin | Next pin after a diagnostic flip of the lamp |
| --- | --- | --- | --- | --- | --- |
| 4 | 0 | 1 | 2 | 1 | 0 |
| 2 | 1 | 0 | 4 | 0 | 1 |

At block k, the pin is site −1−18k at tick 39k. Eight ticks later the
same site is the lamp. At tick 39k+39 the next pin is 18 sites farther
west. The eight ordinary cells to the right of each pin are exactly the
Five packet, 178 in phase 4 and 26 in phase 2, lowest bit first.

The physical test is stronger than agreement of samples. At any
chosen block, change only the lamp cell in a separate run. The next
pin reverses, whichever state was active. The packet guarantee applies
to the unedited orbit. There is no assertion about later packet values
after a diagnostic flip.

## How a signal gets through

The moving register here begins three sites west of Tern's packet
origin. Its 11 cells are 1424 or 212, and its commands are 352301,
493586, 479800. These commands protect the unread field **at the
shifted boundary** while allowing a return inside the register.

The [Tern isolation theorem](../../../Rule30/PentaTernIsolation.lean) requires
an interruption in the original 13-tick screen for any active return.
At tick 39k+13 the original alignment sees 127234 in its 19-cell
command field on both branches. Two eastern continuations give
different results in the screen test. The interruption therefore
occurs at that same turn in every block.

The western half-row is shared by the two starts and is ultimately
periodic. The east from site 8 onward is arbitrary and can be blank.

## Proof and replay

* [DrumMirrorActive](../../../Rule30/DrumMirrorActive.lean) certifies the
  ordinary transition and the one-cell intervention.
* [DrumMirrorClock](../../../Rule30/DrumMirrorClock.lean) establishes all blocks
  and the common ultimately periodic western background.
* [DrumMirrorTern](../../../Rule30/DrumMirrorTern.lean) proves
  `Penta.Tern.Returns`, lamp-to-pin feedback, and the opposite answer
  after one flip.
* [DrumMirrorGap](../../../Rule30/DrumMirrorGap.lean) identifies the exact
  interruption of Tern's screen.

```sh
python -m research drum_mirror_active --pin 0 --blocks 12
python -m unittest discover -s tests -p test_drum_mirror_active.py
```

The finite replay checks the commands, Tern fields, pins, packet cells
and lamp cells. It runs one separate intervention per block. The
proof covers arbitrarily late blocks.

## Scope

This is a two-state recurrence starting in phase 4 or 2. It implements
one-block returns only. A [Tern Mount](../../penta/tern_window/README.md) requires
phase zero at the beginning and the much longer, variable three-child
schedule. The construction has no such scheduler or halt detector.
