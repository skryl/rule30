# The first Duo read already reaches the right turn

A selected [literal Duo command](../latch_duo/README.md)
can drive a physical register on **site 17** at the correct absolute
phase without waiting for a retry. This includes command zero. A
[fast itinerary](../../../Rule30/DoubleRelayBobbinTrackSevenWheelJetSource.lean)
uses no extra padding. A [second itinerary](../../../Rule30/DoubleRelayBobbinTrackSevenWheelJetPace.lean)
makes the arrival clock independent of the tap position. Both preserve
the command itself and all earlier command rays, and both admit a
single-cell intervention on the transmitted bit.

Each installation accepts one chosen command. The initial row depends
on that choice. A comparison across the resulting rows still uses an
external observer. The missing interface is a common channel for the
whole high stream, with no false highs on enabled turns.

## Fixed correction

Write T and A for the actual command tick and site. The first reading
already has `2^60 ≤ A ≤ T ≤ 2A`. The lower bound follows from the
nonempty queue body's leading digit and the upper bound on tap depth.

Set `Q = 146800640`, `D = 64033661`, `d = A − 908358`. Use the lead
team's [Sprint](../../track_chime/sprint/README.md) with subslot zero for d cells.
This takes `Q ceil(d/D) + 13732` ticks. Append one
[additional hop](../../../Rule30/DoubleRelayBobbinTrackSevenWheelJet.lean)
with lane 161, 129,546 spins and turn list [12]. Its cost is 2,096,334
ticks and its width is 908,112 cells. It restores the two required
labels on sites starting at 242. The [Harbor gate](../../forward_loom/b75_harbor/README.md)
takes another 655 ticks to activate the register at the origin.

```text
13732 + 2096334 + 655 = 2110721 = 2097151 + 13570
```

Thus the turn starts at `T + 2097151 + Q ceil(d/D)`. Its date is a
multiple of 1,048,576 with the same residue modulo seven as the
command. Counting the final 655 ticks, the speed for the A − 246 sites
is between 0.436 and 0.437 cells per tick. The
[station proof](../../../Rule30/DoubleRelayBobbinTrackSevenWheelJetStation.lean)
gives the two raw reads, updated register, finite description of the
west, and first detector opportunity. The transition and control for
future turns use the same row.

## A common arrival formula

In the second construction let `h = ceil(T/D)`. One pair of
391-pad Courier hops goes two sites west in exactly Q ticks. Start with

```text
r = floor((D h − d)/(D − 2))
```

such pairs. Now Sprint covers `d − 2r` in exactly `h − r` hops. The
final correction is unchanged. Only placement uses A. The arrival
formula is strictly increasing in T for every admissible position.

| Event | Date |
| --- | --- |
| Turn start M | T + 2,097,151 + Q ceil(T/D) |
| Site 17 reads the head | M + 13,577 |
| Site 17 reads enable | M + 13,578 |
| Next register ready | M + 1,048,576 |

[Jet.script](../../../Rule30/DoubleRelayBobbinTrackSevenWheelJetBank.lean)
instantiates this on the fixed eight-rule compiler for an arbitrary
two-counter program and configuration. Take the high data reads from
the **separate** installations and use their turn dates. Two successive
highs in phases 4 and 0 occur iff the source halts. `Jet.common`
states what would suffice for the physical alarm on one orbit.
It assumes a single armed receiver supplied with exactly those highs
while enabled.

## Check the circuits

```sh
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_seven_wheel_jet --plans
python -m research double_relay_bobbin_track_seven_wheel_jet
python -m research double_relay_bobbin_track_seven_wheel_jet --absolute
python -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_seven_wheel_jet
```

The plan check evaluates the two extreme tap positions on a small
Duo program. The physical runs use two [generated Quiet commands](../post/README.md).
Each run takes one hop into the Harbor gate. Both demonstrations check
the previously read bits, the launch, the returning packet, the active
label and both consecutive site-17 bits. Flipping only the launch cell
changes the data and leaves enable high.

| Source | Rank | Launch tick | Short hop data tick | Absolute launch site | Absolute data tick |
| --- | --- | --- | --- | --- | --- |
| 111 | 4 | 175 | 25,619 | 455,543 | 1,062,153 |
| 001 | 5 | 181 | 25,625 | 455,406 | 1,062,153 |

The short hop is 1,808 sites. The longer demonstration chooses two
different geometries hitting the same first positive turn, with
65 thousand spins each, rounded. It can take several minutes.
The gigantic Duo route itself is checked symbolically in Lean.
