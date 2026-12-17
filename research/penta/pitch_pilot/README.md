# A Rule 30 row supplies Pitch's two contact times

Pitch needs a single read and a single write at each pin. The same
ordinary Rule 30 orbit can mark both, for every pin, independently
of the program, input and wire length. The construction replaces the
distinguished pulse in the [wire](../pitch_wire/README.md). The unmarked
periodic train still releases waiting bits. The wire, its gates, one
spent bit per pin and the input operation remain auxiliary.

At site `−18k−1`, read the 13 cells from six to the left through six to
the right, with the western cell as the low bit. Test both words on
every tick while the pin is enabled.

| Packed word | Increasing site order | First tick | Action |
| --- | --- | --- | --- |
| 2557 | 1011111110010 | `39k` | Admit the gated input |
| 2676 | 0010111001010 | `39k+8` | Sample the masked output, then disable the pin |

The input word never repeats during the eight intervening ticks.
Each pin starts enabled. The clock row itself receives no writes.
Raw words can recur after the second contact. At site −73 the output
word occurs at ticks 164 and 2370 in the replay. The spent bit rejects
the latter.

## Construction and proof

Take the existing five-state rotation profile shifted 835 cells east,
keeping only its negative-index part before the shift. This gives a
fixed 873-cell patch on sites −38 through 834, a 12238-periodic western
tail and a blank east. Every thirteen ticks the exposed western profile
returns six cells farther west. The marker windows lie within that
profile at offset −842 before translation.

In `Rule30.Penta.Pitch.Wire.Pilot`, `clear` checks all 13 phases over
one period and the transition region in parallel with bit masks.
`clearAll` extends this exclusion arbitrarily far west. `first` and
`middle` then give the two first appearances and the intervening gap on
the raw orbit. `exactly` proves the single-use contacts on all sites at
all times. `physical` identifies the pilot component of the joint state
with the free Rule 30 orbit at every tick.

`follows` identifies the live sender, held bits and return arm with
their versions in Pitch's original machine. The [two-cell alarm at
site zero](../pitch_coil/README.md) stays unchanged. `universal` and
`sustained` give its equivalence to termination and its arbitrarily
late recurrence in that case. The alarm belongs to the coupled system.
The separate pure row marks *when* a pin is used, independently of
whether the machine halts.

## Replay

```
python -m research penta_pitch_pilot 12 --through 2400
python -m unittest discover -s tests -p test_penta_pitch_pilot.py
```

The script evolves the complete finite cone for the pilot, scans
each word on every tick and reports the two lists of contacts along
with the number of suppressed later matches.
