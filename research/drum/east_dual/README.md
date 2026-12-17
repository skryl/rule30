# Two remote inputs, two successive Pitch registers

Two ordinary Rule 30 observations on the same orbit can depend on
different initial data. Set only sites +209 and +506 to a and b. The
complete western control tape and all other cells are common. The first
20-cell register has carry 1 and pin a. The next complete register has
carry 1 and pin **a OR b**. Arbitrarily many later
[Carry slots](../pitch_carry/README.md) can follow the second register.

This extends the [single-input handoff](../east_connect/README.md).
Both data bits are initially present. The near bit can erase the far
one. The circuit still lacks a stream of fresh writes during execution
and a stationary halt alarm.

## Reading both packets

Any m ≥ 0 adds m identical 780-tick waits. All cells at +638 and farther
east are arbitrary.

| Event | Tick | Pin site | Pin value |
| --- | ---: | ---: | --- |
| First packet | 2730 + 780m | −1261 − 360m | a |
| Second packet | 4407 + 780m | −2035 − 360m | a OR b |

After 165 turns of 13 ticks each, the two inputs have selected one
of three eastern states. Every twenty additional turns restores that
entire 640-cell state. The preparation repeats that cycle three times
per extra wait. The first release takes 45 turns. When a is low, the
two possible outputs agree in the first 556 cells of the moving frame.
The far input survives at the next cell, 545 sites east of the new pin.
When a is high, both inputs to the second release already agree across
the entire certified region.

The second release takes 129 turns or 43 blocks. Its complete output
allows any subsequent Carry policy. A fixed policy (1,0) gives a copy
of the result at every subsequent slot, drifting west. Every eventually
periodic policy admits an ultimately periodic western background.

### What the first generated pin does

Run a separate comparison in which just that pin is flipped immediately
after the first observation. No command or other cell is changed.

| a | b | First pin | Second pin | Second pin after first-pin flip |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 1 |
| 0 | 1 | 0 | 1 | 1 |
| 1 | 0 | 1 | 1 | 0 |
| 1 | 1 | 1 | 1 | 0 |

The last row exposes the earlier erasure. Lowering the first pin cannot
bring b back after a high a has cleared its stored distinction. In the
two low-a rows the difference in the second result comes from a genuine
physical difference far to the east of the identical first registers.

## A standalone remote OR gate

The same 43-block release works with two independently set single
cells. Start in the first low register with all the same support except
for the ordinary pin at −1 and the eastern bit at +544. For all four
assignments the whole register returns, now with the OR on the pin
at −775 after 1677 ticks. The west remains common and all cells
at +628 and farther east are free. In this installation the two inputs
are still fully independent at the start of the release.

## Proof and replay

The namespace is `Rule30.DrumEast.Dual`.

- [Input](../../../Rule30/DrumEastDualLoad.lean) and [wait](../../../Rule30/DrumEastDualWait.lean)
  check the three-state memory and first pickup.
- [Gate](../../../Rule30/DrumEastDualGate.lean) checks all three incoming states
  with both values of the comparison flip.
- [Installation](../../../Rule30/DrumEastDualInstall.lean) and
  [coordinates](../../../Rule30/DrumEastDual.lean) give the single orbit,
  `pins`, `flipPin`, `live`, `periodic` and `copiesForever`.
- [Standalone gate](../../../Rule30/DrumEastDualOr.lean) proves `inputPair`,
  `same`, `register`, `directPin` and `directLive`.

```sh
make orbit_fast
python -m research drum_east_dual --delay 1 --slots 2
python -m research drum_east_dual --direct
python -m unittest discover -s tests -p test_drum_east_dual.py -v
```

The replay checks the physical commands and every sampled full register
on all four inputs. It runs each ordinary orbit separately from its
one-site intervention.
