# A generated decision at the same site and time on both inputs

The [old reader](PENTA_PATH.md) disclosed a queue's head in its
current time register. With [Veil](Rule30/PentaVeilRun.lean), one
fixed table and equal-length inputs can reach the same time register
and read **opposite generated heads at exactly the same site and tick**.
[Match.noDate](Rule30/PentaMatchShared.lean) proves the distinction.

This example is a two-phase cyclic tag machine. It has just two input
cases. The program is supplied to the external scheduler. The alarm
uses a common contact address and a common public deadline, with a
western preparation that still depends on the input. A finite alarm
for the general five-phase source remains open.

## A write, then a reread

The appendants are `00` and `01`. Delete the first bit, append only on
a one, then alternate the phase. Initial bits have both been consumed
by command 2, counting from zero.

| Input | After 1 | After 2 | After 3 | After 4 |
| --- | --- | --- | --- | --- |
| 10 | 000 | 00 | 0 | empty |
| 01 | 1 | 01 | 1 | 01 |

On input 01 the entire state returns after two deletions, forever.
On input 10 it halts at four. The last bit of the first appendant
produced is the head at command 3 in both cases.

The Rule 30 clock uses `Chime.device [false]`, with 32 ticks per
strobe. Installation uses phase 18 for 10 and 16 for 01. These phases
come from the same [calibration algorithm](Rule30/PentaVeilMask.lean)
on the initial bits. The physical masks at the first four taps are
1001 and 0100 respectively. The input contains no separately supplied
mask for either generated slot.


| Event | Input 10 | Input 01 |
| --- | ---: | ---: |
| First opening, in strobes | 18 | 18 |
| Second opening | 2451 | 19 |
| Third opening | 2459 | 2459 |
| Fourth opening | 2523 | 2523 |
| Raw bit at tick 97,120, site 97,081 | 0 | 1 |
| Raw bit at tick 129,888, site 129,849 | 1 | 0 |

At tick 64,352 two moving rays supplied the masks used to schedule
the generated symbols. At tick 97,120 the second of those rays
supplies the actual fourth head. A further 32,768 ticks on that ray
give its complement. The last two readings are unrelated to the
earlier difference between opening times in the sense that both
read addresses are identical across inputs. Earlier observations,
including the second mask, still predict the outcome.

## Stationary alarm

[Pin](FLARE_PIN.md) translates the source and installs a western strip
for the complemented contact. [Shared](Rule30/PentaMatchShared.lean)
preserves both write masks and all four head reads in that installation.
[Alarm](Rule30/PentaMatchAlarm.lean) proves the common contact is at
site 4,156,635. On input 10 the site-2 oscillator misses its first
high at tick 8,443,155. On input 01 it runs forever. Flipping only
the contact bit reverses the alarm. No flip occurs during normal use.

The sense of causality is limited. The receiver is responsive to
that contact. The append decision, the masked arithmetic and the
selection of a finite command to test still happen outside Rule 30.

```sh
lake build Rule30.PentaMatchShared
make orbit_fast
python penta_match.py
python -m unittest discover -s tests -p test_penta_match.py -v
```

The native replay checks both raw orbits through the complementary
contact. The downstream deadline and all-time silence are Lean results.
