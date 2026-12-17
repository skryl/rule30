# One Duo command reaches the seven-phase receiver

[Script.wired](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFerryResult.lean)
connects the [fixed eight-rule source](../latch_edge/README.md)
for an arbitrary two-counter program and input to a real stationary
[seven-phase register](../seven_wheel/README.md). Choose
any positive expanded command number, positive retry number and live
register state. The bit on **site 17** at the appointed data tick is
exactly that queue head. The same site is high one tick later. The
transition consumes the head in its original phase modulo seven.

This is a single delivery per installation. The installer chooses the
rank, retry and starting state. It does not need to know the bit to
select the route. In particular, initializing state 1 does not establish
that an earlier high was received. Neither further correct deliveries nor
silence before the appointment have been proved.

## Flight time

At a [literal retry](../latch_duo_east/README.md) of
rank `i`, write `T` for its date and `A` for its physical site. We
have `T ≡ 1 mod 1048576` and `A ≥ 248`. Wait `e` ticks in the blank
corridor of the same ray. With `d = A − 246`, launch from `A + e`
and move west through `d + e` Courier hops. Only the first hop can
carry extra padding. The [Harbor gate](../../forward_loom/b75_harbor/README.md)
then presents an active label at the origin.

```text
warm = (2558626 + 3884248 d) mod 7340032
if 2 warm ≤ 3 i + 3    use e = warm, n = 0
otherwise              use e = 2,    n = (391 (d + 2) + 240022) mod 917504

L = T + e + 64360 (d + e) + 187560 n + 655
  = 1048576 m + 13570
1048576 m ≡ T mod 7
```

Each extra tick of waiting shifts the landing by 64,361, a unit modulo
7,340,032. The [arithmetic proof](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFerry.lean)
gives zero padding at every rank from 4,893,353 onward. The
[plan](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFerryPlan.lean) uses
the actual source position. It does not require a target-dependent
time shift after launch.

| Tick | Physical result |
| --- | --- |
| `T + e` | The original head is at the right end of `0110b` |
| `L − 655` | The same packet has arrived at sites 242 through 246 |
| `L + 7` | Site 17 carries b |
| `L + 8` | Site 17 carries 1 |
| `1048576 (m + 1)` | The updated state and the next turn's control are ready |
| `1048576 (m + 1) + 15679` | A detector match starts exactly if the updated state is 3 |

The [mount](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFerryInstall.lean)
uses only the two boundary histories strictly before launch to prepare
the west. The entire nonnegative initial ray is unchanged, as are the
full histories on the chosen command ray and all earlier command rays.
Flipping just the launch cell reverses the data read and leaves enable
high. The initial row has a periodic left exterior and a blank right
exterior. Its finite description can be very large.

The [continuation](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFerryTail.lean)
checks the detector at **every tick** from the next turn onward. Future
inputs are the actual data bits at site 17. For the literal receiver
in state 1, a high on phase 0 triggers a match on every subsequent turn.
The unsolved part is to deliver the rest of the source on the same
installation, including absence of spurious highs.

## Replay

```sh
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_seven_wheel_ferry
python -m research double_relay_bobbin_track_seven_wheel_ferry --full
python -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_seven_wheel_ferry
```

The default prints timing examples using **lower site bounds** for
literal Duo commands. Exact timing for a calibrated tap is available
through `command`. The physical replay uses the smaller generated
[Quiet examples](../post/README.md), translated so
the launch site is 248. It runs two unpadded hops and a phase-zero
update from state 1. These small dates are local to each demonstration.
They do not implement the enormous absolute Duo clock.

| Seed and generated rank | Earlier reads | Launch | Data tick | Data, enable | Next state | First eligible match |
| --- | --- | --- | --- | --- | --- | --- |
| 111, 4 | 1110 | 01100 | 129557 | 01 | 1 | absent |
| Same, flip at (175, 248) | 1110 | 01100 | 129557 | 11 | 3 | 1180235 |
| 001, 5 | 00100 | 01101 | 129563 | 11 | 3 | 1180241 |
| Same, flip at (181, 248) | 00100 | 01101 | 129563 | 01 | 1 | absent |

Each launch word is sampled before the optional edit. The full replay
checks the intermediate hop, final packet, Harbor label, data, enable,
updated register and the 379 detector probes for that one opportunity.
