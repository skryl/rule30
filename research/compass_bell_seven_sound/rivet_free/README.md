# A fixed clock reading an unrestricted eastern row

[Watch the late break](https://rule30.computer/#circuits?demo=growth&mode=rivet&t=649) ·
[Compare the quiet input](https://rule30.computer/#circuits?demo=growth&mode=rivet&word=mute&t=649)

Copy **any binary word literally** at sites 2, 3, 4 and so on.
The receiver needs no further instruction. A fixed western
background and a single separating zero at site 1 suffice.
Each successful contact returns to the same entry condition
after 26 ordinary Rule 30 ticks. The next contact tests the
**evolved** eastern row. No new comparison blocks are installed.

There are literal 168-bit inputs differing only at physical site
165 for which one clock runs forever and the other first breaks
at **tick 649**, after 49 complete pulses. Their first 24 contacts
all give the same quiet pair. At tick 644 the next generated pair
differs. This is a finite example of delayed discrimination. An
unbounded family of such delays with this fixed western row is open.

## Read the raw orbit

All observations use fixed sites and can be made every tick.

* The four sites −4 through −1 mark a beat when their word is
  0000, 0001 or 1000. This marker occurs every thirteen ticks,
  beginning at tick 12, up to and including the first missing
  high or forever. Site 0 carries the high.
* The three sites −4 through −2 read 000 exactly on the second
  marker of each pair, beginning at tick 25. These are the
  comparison results.
* **Alarm if sites −3, −2 and 0 are all zero.** Site −1 can have
  either value. The alarm first fires exactly at the lost high.
  The alarm itself reads neither the time nor a contact history.

The western preparation is the permanent one from
[Rivet Loop](../rivet_loop/README.md), with a
period-2,444 exterior and a fixed patch from −4046 through 0.
Here the entire western side stays independent of the input.
The finite [encoding](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeCode.lean)
has a zero right exterior. The [receiver theorem](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeRun.lean)
even permits arbitrary initial values on the entire ray from site 2.

## What causes the loss

At tick 26j+20 read A at site 1 and B at site 3. Five steps later
the center is high exactly for A = 0 and B = 1. The table gives
six-bit examples in physical site order, starting at site 2.

| Input | A | B | Site 0 at tick 25 | Alarm at tick 25 |
| --- | ---: | ---: | ---: | --- |
| 111000 | 0 | 0 | 0 | Yes |
| 000000 | 0 | 1 | 1 | No |
| 111001 | 1 | 0 | 0 | Yes |
| 001000 | 1 | 1 | 0 | Yes |

The [admission proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeStage.lean)
tracks all possible seven-cell patterns immediately east of
the clock. It permits a fresh arbitrary bit at every step.
At the contact, sites 1 and 2 agree. If site 1 is zero, site
4 is one. The western slab at sites −9 through 0 is fixed.
On *every* continuation of this slab the [five-step output](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeLast.lean)
is given by the following formula, with xᵢ the actual site i at
contact time.

```
high = ¬x₁ ∧ (x₂ ∨ x₃ ∨ ¬(x₄ ∨ x₅))
```

This reduces to ¬A ∧ B on reachable contacts. A high restores
the western alignment and site 1 zero on the next tick. The
other eastern cells need satisfy no conditions at that time.

The [diagnostics](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeEdit.lean)
also apply to every reached contact. Flipping just site 1 or just
site 3 on a quiet pair converts it to an alarm five ticks later.
On either pair with A high, lowering site 1 alone cancels the
alarm. On 00, raising site 3 alone cancels it. The four intervening
rows and the contact row remain silent in every diagnostic. The
marker still arrives on time. These are separate orbits with a
single edit, with no claim about the later continuation.

## A late one-site choice

The [two examples](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeLate.lean)
use packed integers with the low bit at site 1. Drop that separating
zero and read the remaining 168 bits low first for the literal input.

| Example | Packed sites 1 through 169 in hexadecimal | Result |
| --- | --- | --- |
| mute | 1489664fdff572d92925dfcf089f4771700a8c24bfe | Quiet forever |
| loud | 1589664fdff572d92925dfcf089f4771700a8c24bfe | First alarm at 649 |

A [finite certificate](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeSeal.lean)
proves that the mute example enters the eleven-cell permanent
return set after 26 rounds. The loud example produces 00 at
tick 644. Raising just site 3 at 644 cancels its alarm at 649.
The installer copies bits without testing either certificate.

The two-bit condition is a theorem about the evolving Rule 30
row. It does not yet relate those pairs to an arbitrary tag
computation, prove universality, or give unbounded delays for
this eastern input family. The [western single-flip construction](../rivet_loop/README.md)
has unbounded delays with a different preparation.

## Reproduce

The [replay](compass_bell_aperture_seven_sound_rivet_free.py)
evolves the exact light cone. It records the pair five steps
before each observed three-zero marker for diagnostics only.

```sh
python -m research compass_bell_aperture_seven_sound_rivet_free 111001
python -m research compass_bell_aperture_seven_sound_rivet_free loud
python -m research compass_bell_aperture_seven_sound_rivet_free loud --through 649 --flip 644 3
python -m research compass_bell_aperture_seven_sound_rivet_free mute --through 7500
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_rivet_free.py
lake build Rule30.CompassBellApertureSevenSoundPortRivetFreeSignal
```

See [the observer and all four pairs](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeSignal.lean)
in namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free`.
