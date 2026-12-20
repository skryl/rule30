# A parity bit inside a 23-tick pulse train

A 242-ray component can count pulses modulo two without disturbing the
outgoing clock. Every pulse flips its internal state. The clock at the
exit repeats after 23 ticks while the internal word repeats after 46.
A later marker releases the stored bit at the far edge, with a separate
high indicating when to read it.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three --search
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_twenty_three.py
```

The optional search starts with two copies of the input pulse and
explores both possible raw bits for each new ray. It packs the
46 trits into two integer bit planes, keeps closed temporal cycles
and identifies rotations. A successful path visits a column with
two different 23-trit halves and returns to the input pulse up to
rotation. The search recovers the first raw word below. Lean checks
the actual words and transitions independently of the search.

## Signals and coordinates

Ray `n` at tick `t` is physical site `t−n`. An input at cut `n` uses
rays `n−2` and `n−1`. The trit is 2 if the latter is high, 1 if only
the former is high, and 0 otherwise. In **chronological order** the
two clocks and release marker are

```text
incoming     22202121212121212002121
outgoing     21212121212002121222021
marker       21212122220212122001220122212122001220
```

The inverse histories `u` and `v` in Lean and the replay encode the
same clocks in reverse order. The two initial words, with the low
bit on ray `n`, are

```text
0    2824c7b0392a0cda7c25575e78b61ddd924a16428b7d12bcf51837ce93951
1    2ac246039f8bc2200233fb227280de3858988e448758e83f49e1ef62c06d1
```

Start with word `b` and a high on ray `n+242`. After `k` complete
incoming pulses the current word is `b XOR (k mod 2)`. Ray `n+7`
stores this bit. If the marker follows, the outgoing clock lasts
for those `k` periods plus 195 ticks. The following two trits are
12 for bit zero and 20 for bit one.

At every epoch `j`, set `t = 195 + 23j` and observe the four raw cells
in the table.

| Epoch | Ray n+241, ticks t and t+1 | Ray n+242, ticks t+1 and t+2 |
| --- | --- | --- |
| Before k | 00 | 00 |
| At k with bit zero | 01 | 10 |
| At k with bit one | 10 | 11 |

The first high in the strobe position, ray `n+242` at tick `t+1`,
announces the following data bit. Detecting it does not require knowing
`k` in advance. The samples follow a specified moving ray. Behavior after
this first release and between scheduled visits is unrestricted.

## What the proof establishes

- [TwentyThree.flip and internal](../../../Rule30/BobbinRelayRailTwentyThree.lean)
  verify both hidden words and the internal bit on inverse histories.
  [TwentyThree.forward](../../../Rule30/BobbinRelayRailTwentyThreeFront.lean)
  verifies the forward pulses on ordinary Rule 30 ticks.
- [Port.emit](../../../Rule30/BobbinRelayRailTwentyThreePort.lean) checks
  the marker on every valid continuation. [Port.pulse and quiet](../../../Rule30/BobbinRelayRailTwentyThreeStrobe.lean)
  verify the strobe and data at the next ray.
- [Port.schedule and trial](../../../Rule30/BobbinRelayRailTwentyThreePhysical.lean)
  give the physical coordinates. The two literal 24-bit headers in the
  replay are `0xaca1e9` for zero pulses and `0x86015f` for one.
  They use the same downstream plate for each setting of `b`. The
  examples work on blank exteriors.
- [TwentyThree.sample](../../../Rule30/BobbinRelayRailTwentyThreeEmit.lean)
  uses a different, shorter marker to expose the complement of the bit
  at tick `23k + 180`.

The transition theorem accepts any number of incoming pulses followed
by the specified marker. The demonstrated physical headers supply zero
and one. [Supply.build](../../../Rule30/BobbinRelayRailTwentyThreeSupply.lean)
constructs arbitrarily long trains, with no guarantee of this exact
marker immediately after the prescribed length. A uniform construction
producing both the count and the marker, and a connection from the
released bit to another unbounded update, remain open. These results
establish a physical parity component. Universality remains open.

## A two-trit release and an array

[Tap.earlier and ready](../../../Rule30/BobbinRelayRailTwentyThreeShort.lean)
use just the first 16 rays of the plate. Either 20 or 21 following
the last complete incoming pulse suffices. At ticks 23j+11 and
23j+12 on ray n+15 the raw pair is 01 before the release, then
10 for a stored zero or 00 for a stored one. No control over the
following trits is required.

The [memory array](TWENTY_THREE_WATCH.md) uses related 372-ray
tiles. A nine-cell moving window detects its first clock deviation.
A [two-input gate](TWENTY_THREE_GATE.md) uses the clock to control
a raw data bit and produce a recurring output.
