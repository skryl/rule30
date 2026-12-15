# A single flip at a variable generated launch

Watch sites **−32 and −31** every tick from the start. Their first
`00` is also the second of two consecutive lows at −31, when the
13-tick oscillator there first misses a high.

Fix a neutral prefix length p and active size n on the
[Extended Tide program](COMPASS_BELL_SEVEN_SOUND_ENVELOPE.md).
All **2^p binary prefixes** and their two possible active bodies
use the same reference phase, strobe period, moving tap ray, data
width and stationary receiver. Each positive prefix has a different
generated launch time and a different first alarm time. The negative
companion keeps writing forever without disturbing either oscillator.

There is a direct intervention test. On a copy of any positive run,
flip **just the occupied cell** at the first marked launch. This
removes every marked parse there, and the rhythms at −31 and −7
continue in phase forever. The four sites −3 through 0 also keep
their exact phase. On a copy of the negative companion, flipping
that same cell at that same time induces the positive alarm. The
unmodified trajectories use no interventions. The observer needs
neither the launch date nor a strobe.

## The preparation

This uses a new moving-frame preparation. The early flip on the
[earlier common-read rows](COMPASS_BELL_SEVEN_SOUND_LATER.md)
remains a separate question.

Write K for the first positive marked command index, R for the
rank of its generated tape, and k = 3K + 1 for the occupied tap.
At fixed p and n, both K and R are known independently of the
prefix bits. Split the initial Queue rank of each input into

```
E = H + N
N = launch(0, neutral prefix)
H = 2^(42p) × body(active part)
```

Use H₊ and H₋ for the two choices of H, and P₀ = 2^35 for the
original Queue period. Put M = 6929 = 13 × 533 and P = MP₀.
M is congruent to one modulo 16. The odd strobe extension in
`ForwardLoom.Lens` keeps every moving tap location and the complete
program table. The same gap calibration works, since multiplying
H₋ − H₊ by M preserves its 2-adic valuation. At the selected tap
choose one reference phase giving high at MR and low at
M(R + H₋ − H₊).

Install the standard receiving plate for time T = P(R − H₊).
The template uses reference age MH. Its fitted region stops just
before the selected ray. For the actual prefix, take the moving
frame of this template at time D = PN, so the installed input
cell at i is the template cell at i + D at time D. This is a
finite-word preparation with fixed tails. For each active body,
**all prefixes come from one reference trajectory**. The initial
Queue rank is exactly E and the physical strobe period is P.
The cells strictly east of the moving ray distinguish all the
inputs at every common time.

## Why the launch triggers the alarm

Write d = D/533. The launch is at U = T − D = P(R − E₊). Its
site is the fixed ray intercept 40T + 320 plus U. The plate has
the right alignment at this earlier date, because

```
41(U + 7 + 13 × 40d) + D = 41(T + 7).
```

Thus the one exposed bit belongs to the generated Queue head
at U itself. No plate repair is required after flipping it.

| Event | Tick in the ordinary positive run |
| --- | --- |
| First raw marked launch | U |
| First four-site break | F = 130U + 961 + 1677 × 40d |
| First double low at −7 | F + 13 |
| First double low at −31 and spatial 00 | F + 98 |

The identity F + 2210d = 130T + 961 gives distinct F for all
prefixes of the same length. The western copies 533j sites away
respond 1677j ticks later. For 4j ≤ U even their two-site alarms
still lie inside the first marked command. The single edit at U
silences all of them forever.

## Scope and checks

The construction covers arbitrary binary **neutral prefixes** and
the two promised active Tide bodies. Varying n allows unbounded
generated passes before the first mark and yields a nonregular
separation on raw words. There is one prepared contact per
trajectory. The preparation uses the known positive rank for
that size. An unknown first mark of an arbitrary cyclic tag run
would require a further construction.

Import `Rule30.CompassBellApertureSevenSoundFrameFamily` and open
`Rule30.Watched.Control.Seven.Edge.Sound.Frame`.

* `family`, `complete`, `uniqueDate`, `epochAt` and `readback` prove
  the shared geometry, frame law and distinct times and rows.
* `encoded`, `footprint`, `moves`, `command`, `sim`, `correct` and
  `inseparable` connect actual Queue moves to the all-tick detector.
* `traces`, `ongoing`, `receiver`, `inside`, `single`, `free` and
  `inducedBoth` give the chronology and intervention results.

```sh
python compass_bell_aperture_seven_sound_frame.py 3 1 --example
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_frame.py'
```

The first command checks all eight source pairs through command
311 and their exact launch and alarm arithmetic. It also runs a
small synthetic Rule 30 contact with two different frame shifts.
The two-site alarms arrive at ticks 70479 and 68269. With the
single contact bit flipped, neither sample alarms through its
checked horizon. The full installations and eternal negative
claims are Lean theorems.
