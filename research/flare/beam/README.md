# What a raw command does at a bare Flare boundary

A genuine [moving command](../../double_relay_bobbin_track/beam/README.md) can arrive
as one bit with a long stretch of zero cells to its east. What happens if
the [Flare](../../compass_queue/flare/README.md) background reaches the cell immediately
to its west?

At 16 of the 143 possible phases a one sends a westbound wave and a
zero keeps the oscillator intact forever. This is a useful **one-shot
receiver**. It also explains why a succession of such contacts cannot
serve as repeated independent attempts at a single alarm. At a bare
boundary the *first* contact with at least 386 blanks already decides
whether the detector will ever report.

## One short contact

At tick zero set every cell i strictly west of x to the Flare bit at
index `38+i` modulo 143. Set `x=86+143k` for any k ≥ 0. There is no
special guard word between the background and the beam.

* Put 100 beginning at x. Every continuation to the east gives the
  first 00 at site 2 ending at tick `171+286k`. At k = 0 the first
  missing high is tick 171.
* Put 000000 beginning at x. Every continuation gives the original
  clock forever.

The first bit is the command. Only two further zeros are needed for the
positive result and five for the negative. The short bounds matter.
At x = 86 continuing `00000` with `1111` and then zeros gives a report
at tick 248. Continuing `10` with `111` and then zeros avoids the
expected tick 171. The tests replay these exceptions.

At a later time t the same receiver needs `38+x+39t ≡ 124 mod 143`.
For x = 8 + 13n the first 00 then ends at `t+15+26n`, provided the
receiver started armed, stayed quiet, and the west side still agrees
with the background at contact. A high launches the existing
[wave](../../../Rule30/CompassQueueFlareWave.lean) at age two. A low enters
the [shield](../../../Rule30/CompassQueueFlareShield.lean) at phase ten.
[Signal](../../../Rule30/FlareBeamSignal.lean) proves these implications.

## All possible phases

Suppose x ≥ 395. At the contact tick, put the ordinary Flare background
to its west with phase p at x, where `p−x ≡ 12 mod 13` for the site-2
receiver. Then put a bit at x and 386 zeros to the east. Everything
beyond these cells is unrestricted. The results below hold on a
receiver that started armed and has stayed quiet.

| Response to bit 0 | Response to bit 1 | Phases |
| --- | --- | ---: |
| Shield | Wave | 16 |
| Wave | Shield | 15 |
| Wave | Wave | 102 |
| Shield | Shield | 10 |

Every entry reaches a wave or shield within 382 ticks of contact and
within seven cells of x. A wave reaches the detector regardless of
later interference from the east. A shield keeps the detector quiet.
In particular, changing any part of the eastern continuation at contact
cannot affect the eventual decision. The bound of 386 is sufficient.
No minimality claim is made for the whole table.

[The packed cone](../../../Rule30/FlareBeamCone.lean) tracks 400 cells stepping
one cell west per tick. It keeps the exact background below the window.
[The table](../../../Rule30/FlareBeamTable.lean) supplies a time, position and
wave or shield phase for each of 286 inputs. Lean checks each
trajectory by ordinary Rule 30 and proves the [eventual verdict](../../../Rule30/FlareBeamResult.lean)
and [phase counts](../../../Rule30/FlareBeamCases.lean).

## Consequences for the halt search

[TrackLanding](../../../Rule30/TrackLandingBeam.lean) proves that every command
offers an authentic read in every phase of this background. The blank
margin there is `3i+3` for command i, enough for the entire table from
i = 128. The phase is the one the background *would* have at that
event. The theorem does not place this background to the west of an
actual moving command. The necessary physical connection is still open.

An ordinary high can occur on a live computation. A system relying
on an unmodified contact therefore needs to qualify the incoming event
beforehand. A reusable receiver would need a different interface, such
as a guard between the beam and the periodic region.

```sh
make orbit_fast
python -m research flare_beam 124 --certificates
python -m unittest discover -s tests -p test_flare_beam.py
lake build Rule30.FlareBeamCases
```

The Python search checks complete five- and nine-cell prefixes. Its
generic certificate for phase 124 uses more blanks than the dedicated
short proof. The AVX replay checks all phases on an explicit finite
interval. The infinite shield and arbitrary-continuation claims use Lean.
