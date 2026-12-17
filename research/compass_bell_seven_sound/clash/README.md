# A computed mark controls a period-13 clock

Watch sites **−3 through 0 for 0010 at every tick**. Two incoming
fronts carry independently chosen integers m and n. A first arrival
from either side breaks the clock. A simultaneous arrival cancels
the break and the clock continues forever.

The source can be the single, growing [Rise cyclic tag table](../../compass_bell/crest_rise/README.md).
There are two ways to install a signed walk.

* Using its two populations directly as m and n gives the exact
  alarm on **every** walk. This is a verdict only.
* When the two populations are 2ᵐ and 2ⁿ, install their exponents.
  Then **site 7 carries the exact mark of every live pass**,
  through the first mark or forever. This holds for any order of
  steps with those populations.

The receiver uses no pass number. Absolute sites −4 through −1
show 1001 at tick 12 and every 13 ticks thereafter until the alarm,
with no intermediate pulses. The output at site 0 is high on every
pulse up to the first loss. The alarm is a low on a pulse. On an
equal input the pulse and its high return at exactly those times
forever. Site 0 alone can vary between pulses.

| Walk | m | n | First marked pass | First marked command | First 0010 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 111100000000 | 2 | 3 | 2 | 365 | 3,600 |
| 111111110000 | 3 | 2 | 2 | 365 | 3,613 |
| 11110000 | 2 | 2 | Never | Never | Never |

These examples use the exponent installation. Numbering starts at
zero. The first two runs have generation lengths 42, 96 and 231
through their first mark. The first four generations of the third
have lengths 30, 66, 156 and 378 and the growth continues forever.

## What the physical gates do

Write T(j) = 232 + 1,677j. At this tick A is the conjunction of
sites 6 and 7. B is site 8. Read the following table through
the first arrival and, on a tie, at every later T(j) as well.

| A | B | Site 7 at T(j)+3 | Site 7 at T(j)+7 | Site 5 at T(j)+11 | Receiver |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 1 | 0 | 0 | Continues |
| 1 | 0 | 0 | 1 | 1 | First loss at T(j)+14 |
| 0 | 1 | 0 | 1 | 1 | First loss at T(j)+27 |
| 1 | 1 | 1 | 0 | 0 | Locked forever |

A is high exactly when j = m and B exactly when j = n on these
tests. After equality, both stay low at all subsequent tests. For
the exponent installation these are the two original population
digits for the current pass. The [source proof](../../../Rule30/CompassBellApertureSevenSoundPortClashRise.lean)
connects their XOR to the actual generated delimiter at the
marked command. This uses the Rise identity for the signed weight
in each live generation. The mark is read directly from one
physical cell without applying that identity at runtime.

A separate [one-cell diagnostic](../../../Rule30/CompassBellApertureSevenSoundPortClashCausal.lean)
checks every test up to and including the first arrival. Changing
only site 8 at T(j) flips the intermediate site 7 at T(j)+3.
Changing **only that intermediate site 7**, in a separate run,
reverses whether the alarm occurs within the next 24 ticks.
Every earlier 00 contact admits the same change. The number of
these opportunities is unbounded. On a 10 contact the change
prevents every future alarm. On an 11 contact it produces a first
alarm 24 ticks later. On a 01 contact the exclusion is proved
through that 24-tick window. The ordinary run has no edits.

## Installation and scope

The seam is fixed at 0. The west side depends only on m. As in
[Meet](../meet/README.md), the installer uses
left-permutive inversion in an undisturbed periodic medium. This
time it prepares high bits at sites 6 and 7 at T(m). The east
side depends only on n and carries one packet beyond site
533n + 82. A finite patch uses 533(19 + 129m) western cells and
533n + 98 eastern cells. At a common padded size for m,n ≤ r a
left-to-right finite-state predictor of the verdict needs at least
r+1 states. The installer never compares the counts.

The first occupied comparison has one of three outcomes. A sole
western arrival sends a request after thirteen ticks. The eastern
packet alone sends one after twenty-six. Both together reach a
closed set of prefixes in two ticks. A separate finite cone checks
all eleven final ticks of the western approach. No date or bit
from the passive observer controls the Rule 30 update.

This gives a nonregular decision on the marked inputs. By
[Drain](../../general/drain/README.md) the same verdict is equivalent to empty-tape
halting of the compiled program, with a unique terminal singleton.
It does not give the physical timing of that compiled program.
The exponent installation compresses the two initial populations
to the positions of their single set bits. The physical row
forgets the order of the walk and supplies no whole-tape simulation
of Rise. The construction does not cover arbitrary initial tapes
of the six-phase table or prove universality.

## Reproduce

```sh
python -m research compass_bell_aperture_seven_sound_clash 111100000000 --power
python -m research compass_bell_aperture_seven_sound_clash 11110000 --power --flip 3589 7
python -m research compass_bell_aperture_seven_sound_clash 10100
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_clash.py
lake build Rule30.CompassBellApertureSevenSoundPortClashCausal
```

The replay executes Rule 30 directly and checks the cyclic tag
program separately, one binary pop at a time. Finite samples of
silence are supplemented by the all-time proof in namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash`.
See [the clock](../../../Rule30/CompassBellApertureSevenSoundPortClashAlarm.lean),
[per-pass bits](../../../Rule30/CompassBellApertureSevenSoundPortClashPin.lean),
[the encoding](../../../Rule30/CompassBellApertureSevenSoundPortClashCode.lean)
and [the intervention windows](../../../Rule30/CompassBellApertureSevenSoundPortClashControl.lean).
