# Two independent inputs steer a stationary halt prediction

Two cells in an eight-rule input independently hold bits a and b.
**Rule 30 computes their AND in 11 ticks.** A high result sends a
marker west. A low result keeps it going east and leaves site zero on
its exact 137-tick oscillator forever. In the smallest example the
first stationary report completes at tick 557.

| Literal bits | Gate at tick 11 | Site zero | Eight-rule outcome |
| --- | --- | --- | --- |
| 00 | 0 | Quiet forever | Live |
| 01 | 0 | Quiet forever | Live |
| 10 | 0 | Quiet forever | Live |
| 11 | 1 | Reports | Terminal cycle |

The physical gate predicts the eventual outcome on this family. The
later cyclic-tag commands have a separate external moving reader.
Detecting general unknown-time halt events remains open.

## One physical gate

Choose distance index r ≥ 0 and put J = 137(r + 1). The
[only variable cells](../../../Rule30/TrackChimeCrossbarPins.lean) for any given
length and distance are J + 30 and J + 34. There are no duplicates or
compensating changes. The computed output occupies site J + 27.

The [intervention proof](../../../Rule30/TrackChimeCrossbarCausal.lean) applies
to all four inputs. Overwrite just the output cell at tick 11.

* Forcing one produces a westbound marker at J − 12 at tick 142.
* Forcing zero produces an eastbound marker at J + 6 at tick 66.

Either way the set value controls the subsequent stationary report.
The ordinary inputs require no intervention.

The [station](../../../Rule30/TrackChimeCrossbarAlarm.lean) uses the
[Steer signal](../../quick_library/steer_signal/README.md). On every tick t check
for 1 at t, 0 at t + 1 and 0 at t + 11, all at site zero. In the
positive branch the first completion lies between J and
201 + 65 ⌊(J − 14)/19⌋ inclusive. Distance can grow without bound.

## The same two cells in the eight-rule program

Use the fixed [Latch](../../double_relay_bobbin_track/latch/README.md) payload
`01001`. For size index m ≥ 0 let L = 191 × 4ᵐ. The literal input
has 73 + 1024L digits. The [Uniform row](../../../Rule30/TrackChimeCrossbarRow.lean)
begins at J − 20 with `1001`, followed by these input blocks.

| Block | Width | Contents |
| --- | ---: | --- |
| Plate | 16 | `1100110100001100` |
| Marker | 30 | `0x2a9c7f2a`, low bit first |
| Inputs | 29 | `0x11100182 + a + 16b`, low bit first |
| Padding | 1024L − 2 | Zeros |

The usual table header, final one and blank eastern background follow.
The western background is the same 137-periodic plate for every run.

The logical computation independently gives the same answer.
After [ten sweeps](../../../Rule30/TrackChimeCrossbarSeed.lean) the 11 input
has become L + 1 zeros in phase zero. All three other inputs have
coalesced to `0000010010` followed by L zeros in phase one.
[Two sweeps](../../../Rule30/TrackChimeCrossbarPad.lean) divide the extra zero
length by four while it is divisible by four. At 191 extra zeros,
eight more sweeps bring the live cases to the same two-cycle.
[Lean excludes](../../../Rule30/TrackChimeCrossbarLive.lean) any earlier
singleton on those three runs and proves terminal entry on 11.

The [external moving reader](../crank/README.md) on these exact
rows sees three highs ten commands apart iff the fixed station reports.
For r ≤ L, including r = m, the
[station's deadline](../../../Rule30/TrackChimeCrossbarTiming.lean) precedes
every scheduled moving read. The gate derives a small answer directly
from the input and never needs to wait for those later highs.

## Reproduce

```sh
lake build Rule30.TrackChimeCrossbarTiming
make orbit_fast
python -m research track_chime_crossbar --full
python -m unittest discover -s tests -p test_track_chime_crossbar.py
```

The replay uses all four 195,657-digit inputs and the same four runs
with a gate reversal. At r = 0 the pins are sites 167 and 171 and the
output is site 164. The first completion at 557 is a replay measurement.
Lean proves the bounds and infinite quiet traces for all m and r.
