# A genuine Pitch lamp returns after two slots

The [circulating pair](DRUM_EAST_ROLL.md) now has a source and a
receiver on the same ordinary Rule 30 orbit. The full phase-one
register carries a bit on its pin and emits it on the actual
[Pitch](PENTA_PITCH.md) lamp two blocks later. That lamp reaches an
eastern write port. Its value returns on the pin **two slots later**,
with the other pending bit still read in between.

Set only sites +209 and +219 to a and b. All four pairs use one common
ultimately periodic west. The initial east from +698 is arbitrary.
Each slot is 220 blocks, or 8,580 ticks. The register shifts 3,960
sites west per slot. Slot j starts with a pin at block 90 + 220j.

| Event | Tick | Site |
| --- | ---: | ---: |
| Phase-one input pin | 3510 + 8580j | −1621 − 3960j |
| Genuine block-2 lamp | 3596 + 8580j | −1657 − 3960j |
| Eastern write port | 10452 + 8580j | −4319 − 3960j |
| Other bit on the pin | 12090 + 8580j | −5581 − 3960j |
| Returning bit on the pin | 20670 + 8580j | −9541 − 3960j |

## Test the path

On an ordinary run the alphabet of the two-cell queue is binary.
The pair (a,b) becomes (b,a) and both lanes recur forever. In a
separate experiment invert just the source lamp. The write port
is reversed 6,856 ticks later. The intervening pin still shows b.
The following pin shows NOT a, and every subsequent read of this
lane stays reversed. The other lane is unchanged forever.

There is an independent test at the write port. Setting its actual
cell to w gives (b,w), whether or not the earlier lamp was flipped.
The whole 690-cell storage interface and the unread western stock
return in all cases. These experiments diagnose the path. The
ordinary circuit needs no write by an outside process.

This supplies a physical delay of two slots with two live records.
The general Pitch address uses a growing delay. Routing a growing
number of simultaneous records and operating a stationary halt
alarm on this same orbit remain open.

## Lean and replay

The namespace is `Rule30.DrumEast.Lamp`.

- [Core](Rule30/DrumEastLampCore.lean) identifies the actual lamp.
  [Ordinary](Rule30/DrumEastLampRide.lean) and
  [flipped](Rule30/DrumEastLampFlip.lean) transfer tables verify all
  eight cases using one [common transport](Rule30/DrumEastLampTape.lean).
- [Cycle](Rule30/DrumEastLampCycle.lean) and
  [live interface](Rule30/DrumEastLampLive.lean) prove indefinite
  operation and repeated [port writes](Rule30/DrumEastLampPort.lean).
- [Orbit](Rule30/DrumEastLampOrbit.lean) proves `pitch`, `visible` and
  `periodic`. [Source test](Rule30/DrumEastLamp.lean) proves
  `oneLamp`, `changedPort`, `reread` and `overwriteAtPort`.

```sh
make orbit_fast
python drum_east_lamp.py --slots 4
python drum_east_lamp.py --slots 4 --flip 0
python -m unittest discover -s tests -p test_drum_east_lamp.py -v
```

The replay prepares just the needed prefix of western commands.
It checks every command, every full queue state, the input packets,
the lamps and the write ports. Flips and writes are optional diagnostics.

