# A generated decision at the same site and time on both inputs

The [old reader](../path/README.md) disclosed a queue's head in its
current time register. With [Veil](../../../Rule30/PentaVeilRun.lean), one
fixed table and equal-length inputs can reach the same time register
and read **opposite generated heads at exactly the same site and tick**.
[Match.noDate](../../../Rule30/PentaMatchShared.lean) proves the distinction.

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
come from the same [calibration algorithm](../../../Rule30/PentaVeilMask.lean)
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

[Pin](../../flare/pin/README.md) translates the source and installs a western strip
for the complemented contact. [Shared](../../../Rule30/PentaMatchShared.lean)
preserves both write masks and all four head reads in that installation.
[Alarm](../../../Rule30/PentaMatchAlarm.lean) proves the common contact is at
site 4,156,635. On input 10 the site-2 oscillator misses its first
high at tick 8,443,155. On input 01 it runs forever. Flipping only
the contact bit reverses the alarm. No flip occurs during normal use.

The sense of causality is limited. The receiver is responsive to
that contact. The append decision, the masked arithmetic and the
selection of a finite command to test still happen outside Rule 30.

```sh
lake build Rule30.PentaMatchShared
make orbit_fast
python -m research penta_match
python -m unittest discover -s tests -p test_penta_match.py -v
```

The native replay checks both raw orbits through the complementary
contact. The downstream deadline and all-time silence are Lean results.

## Triggering on the generated cell itself

[Direct](../../../Rule30/PentaMatchDirect.lean) installs an
[inverter](../../../Rule30/FlareInverter.lean) at the fourth head.
Rule 30 implements this on the next tick since its local rule on
the neighborhood `1,0,b` gives the complement of `b`.
There is no need to wait for another half-period.

| Start procedure | Fourth head on mounted row | Complement one tick later | First missing high on 10 |
| --- | --- | --- | ---: |
| Length given | x = 3,108,082 at t = 97,120 | x = 3,108,081 | 6,313,280 |
| [Length read from two flags](../../../Rule30/PentaMatchBoot.lean) | x = 4,156,740 at t = 129,888 | x = 4,156,739 | 8,443,364 |

In the second experiment the seed phases are 10 and 24. Both
input-length probes survive on the alarm-equipped row, starting
at t = 0. In both experiments all four heads and both generated
masks survive. The oscillator at x = 2 runs forever on 01.
Reversing only the fourth head at the contact swaps the verdict.

These are two separate installations. Each uses an appointment
chosen in advance and an input-specific western strip. The
[prior-copy result](../../../Rule30/PentaVeilPrior.lean) explains a real
difficulty in sharing this strip. At a common generated singleton
appointment with opposite heads, the two rays already differed
one full period earlier. A construction that requires equal
strict pasts on those rays cannot apply here.

```sh
lake build Rule30.PentaMatchDirect
python -m unittest discover -s tests -p test_penta_veil.py -v
```
