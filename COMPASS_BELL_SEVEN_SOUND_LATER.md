# One later read for many generated launches

Watch sites **−32 and −31**, starting at tick zero. Their first
`00` coincides with the first time the 13-tick oscillator at −31
misses a high. The second of two consecutive lows at −31 detects
the same event, using one bit of memory. The detector takes no clock
or calibration as an input.

On the [Extended Tide program](COMPASS_BELL_SEVEN_SOUND_ENVELOPE.md)
a single installation geometry now handles **arbitrarily many different
physical launch times**. The receiver reads the moving ray once, after
all of those possible launches. This common read and the subsequent
oscillator break still lie inside the actual marked command in each
positive run. Each negative continues to write indefinitely. Its
oscillators stay in phase forever.

## What is shared

Fix the active size n and neutral prefix length p as in
[Current](COMPASS_BELL_SEVEN_SOUND_CURRENT.md). The two bodies have
identical symbol counts. The positive comparison takes arbitrarily many
generated passes as n varies. Write K for the first marked command
index on a positive, P = 2^35 for the installed header period, R for
the launch rank of the generated positive tape at K, and E for the
rank of the actual input. K and R depend only on p and n.

| Quantity | Value |
| --- | --- |
| Positive marked launch U | P(R − E) |
| Common receiver read T | PR |
| Physical site of the read | 41(T + 7) + 33 |
| First four-site phase failure F | 130T + 961 |
| First two-site and single-site alarms | F + 98 |

All 2^p positive prefixes have distinct U. For every prefix, both
active bodies have the same read time, data width, moving tap
geometry and receiver plate. At T the complete half-line strictly
west of the tap is identical among all these rows. The observed bit
at the tap is high exactly on positives. Even the cells strictly
east of the moving tap distinguish the whole original input at every
common time. For all western stations j with 4j ≤ T, the alarms
shifted by 1677j are still inside the original marked command.

The phase of the reference clock can depend on the neutral prefix.
For each n it comes from a bounded list independent of p. Define

```
h(n) = 1 + (Ratio.address n − 84(n+1) − 3)
```

using natural-number subtraction. At p = h(n) + m, one and the same
reference phase handles at least 2^m distinct positive launch times
and all their negative companions. On this subfamily the only
varying argument to the placement function is E itself. This is a
family of separate autonomous runs, each with one prepared later read.

## Choosing the phase

Let D be the rank gap from the positive input to its negative
companion. At fixed p and n it is independent of the prefix. Let k
be the selected tap address 3K + 1. Put L = 2^(h(n)−1). Then DL is
an odd multiple of 2^k. On the reference trajectory sample that tap
at ages E₊ + R + Di, where E₊ uses the neutral prefix with the fixed
positive template. The sample at i+L complements that at i. Thus
some adjacent samples among indices 0 through 2L are high then low.
Use Di for the first such i as the reference phase.

The active input body plays no role in this phase search. It enters
through its own raw initial rank. The search is finite and may be
enormous. The construction uses the special Tide promise and its
known generated target rank. Its generalization to an unknown
first mark in an arbitrary tag run remains open.

## What changes under edits

At U, changing just the occupied moving tap removes **every** marked
parse there and forces a low on the same moving ray at T. This
single early edit can also affect cells of the receiving plate. Its
effect on the ultimate oscillator has not been established.

A separate diagnostic at U can also keep the plate intact at T.
The launch cell is the highest modified site. At most 40(T−U)+115
consecutive sites, ending there, can differ. This compensated
diagnostic again removes every marked parse. At T only the one tap
differs, and all the oscillators continue forever. Changing only
that one cell at T gives exactly the same future. Both early
diagnostics and the single edit at T are interventions on copies.

## Verification

Import `Rule30.CompassBellApertureSevenSoundFamily` and open
`Rule30.Watched.Control.Seven.Edge.Sound.Later`.

* `family`, `distinct`, `available`, `launchTime` and `recognize` give
  the phase count, distinct launch times and distinguishable orbits.
* `advancing`, `occupied`, `command`, `sim` and `correct` prove the
  actual loaded raw moves and the all-tick simulation.
* `traces`, `ongoing`, `inside` and `released` cover positive
  chronology, perpetual negative activity and western stations.
* `one`, `removed`, `span` and `diagnostics` separate the edits.

```sh
python compass_bell_aperture_seven_sound_later.py 3 1
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_later.py'
```

The first command checks eight different positive launch times at
command 311 and one common 1001-bit read time. The large shared-phase
subfamily theorem requires longer prefixes. The executable separately
checks the phase selector on a small real moving tap and both edits
on short physical Shell examples. Lean handles the full tag
installations, every intervening tick, and infinite silence.
