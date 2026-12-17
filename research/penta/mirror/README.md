# A receding mirror returns one stationary column to itself

**[Lean result](../../../Rule30/PentaMirrorSource.lean).** Start a Rule 30 row
with a [Toll station](../../penta_toll/station/README.md). Attach an auxiliary
half-line at site −1. Every tick the half-line reads that cell and
can raise the next value of the same cell. No other Rule 30 update
changes. A fixed alarm on the main row occurs exactly when the encoded
two-counter program halts, and then occurs arbitrarily late.

The whole system has a fixed local update. The mirror is **auxiliary**.
It has unbounded space and its own state. The measured alarm is on
the row that receives these interventions. Proving the same result for
ordinary Rule 30 from a finite input between fixed periodic tails is
still open.

## A shift, a turn and a return

All coordinates below are relative to the pin at −1. The mirror
starts there. Its own track has only one mark. In addition each
[site](../../../Rule30/PentaMirrorLane.lean) stores a four-valued clock color
and three bits. The update has radius one and uses the same rule
for all D and N.

* The entire pin trace moves east at one site per tick. Each site
  also keeps its previous eastbound bit for one tick.
* A clock pattern moves west at one site per tick. Its colors tell
  the mark to advance, wait, reflect the current bit, or reflect the
  previous bit. Reflection also keeps the mark still.
* The reflected bits move west at one site per tick. At the pin the
  returning bit is ORed with the ordinary local update.

## Timing with no counter

Put P = 69,537. For even D ≥ 2 and N ≥ 1 the k-th reflection uses
the two ray coordinates below. Here t is the tick and x is the
nonnegative distance east of the station.

    t + x = PD(N + k)
    t − x = Pk + 8 + (k mod 2)

These two coordinates are even. The first is the desired arrival
tick at site −1. The second identifies the eastbound bit at the
mirror. On odd k it is one tick late, so the mirror uses its previous
bit. Either way it sends precisely the original value at tick Pk + 8.

The [initial tape](../../../Rule30/PentaMirrorTape.lean) waits eight ticks, then
lets the mark run east. At index PD(N + k) it starts a brake interval
of length P+1 for even k and P−1 for odd k. Only its first color
reflects. Between intervals the mark advances every tick. While it
advances t−x stays constant. While it waits t−x catches up by the
exact amount needed for the next reflection. The clock tail repeats
after 2PD positions and is identical for delays of the same parity.

[Meet](../../../Rule30/PentaMirrorMeet.lean) proves the position at every
reflection. [Echo](../../../Rule30/PentaMirrorEcho.lean) proves exact output
for **any** input trace, including activity at every intervening
tick. [Coupling](../../../Rule30/PentaMirrorStation.lean) proves the joint
evolution agrees with the stationary interpreter tick for tick.

## Replay

```sh
python -m research penta_mirror 10011 --factor 2 --delay 1
python -m unittest discover -s tests -p test_penta_mirror.py -v
```

This small example tests transport alone. The interpreter uses a
much larger D. The replay steps the marker every tick and evaluates
straight shifts by their source index. Every off-phase input in a
supplied turn is the complement of the requested bit.

| Send tick | Bit | Reflection tick | Distance east | Return tick |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 69,541 | 69,533 | 139,074 |
| 69,545 | 0 | 173,847 | 104,301 | 278,148 |
| 139,082 | 0 | 278,152 | 139,070 | 417,222 |
| 208,619 | 1 | 382,458 | 173,838 | 556,296 |
| 278,156 | 1 | 486,763 | 208,607 | 695,370 |

## One fixed installation and a physical constraint

[Uniform](../../../Rule30/PentaMirrorUniform.lean) fixes both the entire
initial Rule 30 row and the mirror. A finite preload on the same
westbound shift carries [all the input](../../penta_toll/station_coupled/README.md).
[Screen](../../../Rule30/PentaMirrorScreen.lean) proves fixed-site halting
equivalence and marks exactly the cells changed by the auxiliary gate.

A high admission has a low immediately to its east. Under Rule 30,
if the new cell at 0 is low, the old bit at −1 equals the OR of the
old bits at 0 and 1. Hence the new pin at −1 equals the XOR of the
old bits at −2 and −1. No eastern continuation can alter that value
and preserve the low at 0. [Outside](../../../Rule30/PentaMirrorOutside.lean)
proves that every input has such an intervention and no unmodified
orbit can copy all three columns literally. This leaves open receivers
that change the western cells earlier or encode the bits differently.

Run `python -m research penta_mirror_contact` for a five-turn example. At tick
278,147 the two western bits are 11. At the next tick the true
pin and its neighbor are 00. A delivery asks for 10, which no choice
of the eastern predecessor bits can give.
