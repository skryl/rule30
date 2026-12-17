# One cell controls zero, one or infinitely many stationary alarms

The [stationary NAND return](../reel_station/README.md) computes
a contact at site 1. Its value controls both the next stored A and
the physical alarm. A one-cell diagnostic at either of two consecutive
visits changes the entire future count.

Start in 100, supply n zeros, two ones, then zeros forever, and let
D = 12,228(n + 2). Use the same initial row in all three experiments.

| Intervention | Resulting alarm starts |
| --- | --- |
| None | D + 910, then every 12,228 ticks forever |
| Site 1 at D − 12,228 + 12, low to high | D − 12,228 + 910 only |
| Site 1 at D + 12, high to low | None, ever |

Both readers give those exact starts. One looks for a fixed 4,580-site
spatial word at −4946. The other watches site −851 for a fixed sequence
of 4,096 samples, including words beginning before the edit. Neither
needs the visit index or a clock.

## What the edit does

At the earlier visit the register holds 101. At the later ordinary
visit it holds 111. More generally, at any visit starting with 1B1
and incoming bit H, the unedited contact equals B. The ordinary
return writes (¬B, 1, H). Changing just the contact writes (B, 1, H)
instead. The whole western continuation is unchanged at the return.

| Input | Tick 11 at −1, low bit first | Site 1 at tick 12 | Usual launch phase | Edited phase |
| --- | --- | ---: | ---: | ---: |
| 101 | 1101 | 0 | 3 | 0 |
| 111 | 11001 | 1 | 0 | 3 |

The extra fifth bit in the second row is forced even with the entire
eastern exterior free. It guarantees the changed phase for all
continuations. The command 3547574 and all subsequent commands are
identical across the experiment.

The two alarm histories after changing the contact are identical to
those obtained by changing B alone twelve ticks earlier. This is a
claim about all alarm starts, not equality of all raw samples. The
proof uses the common prefix at the sensor plus a ten-tick blank
interval to exclude a spurious word crossing either edit.

The early change produces 011 on the next visit and then 100 forever.
The late change produces 110 and then 100 forever. With no edit the
station writes 010 and holds it. These are comparisons of freely
evolving rows after a single intervention. The register remains
bounded and the incoming bit stream is prescribed independently.

## Replay and proofs

```sh
make orbit_fast preload_fast
python3 -m research double_relay_reel_station_wire 1 --following 3
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station_wire.py'
lake build Rule30.DoubleRelayReelStationWireCount
```

The ordinary replay finds starts 37594, 49822 and 62050. The earlier
change leaves exactly 25366. The later change leaves no match. The
simulation samples each tick before applying the specified change.

The namespace is `Rule30.DoubleRelay.Reel.Station.Wire`.

* [Wire](../../../Rule30/DoubleRelayReelStationWire.lean) proves the switched
  launch and physical return for either contact value.
* [WireLamp](../../../Rule30/DoubleRelayReelStationWireLamp.lean) compares all
  starts from the contact row onward.
* [WireTrial](../../../Rule30/DoubleRelayReelStationWireTrial.lean) proves
  `sameColumn` and `sameLamp` for arbitrary prehistories reaching 1B1.
* [WireCount](../../../Rule30/DoubleRelayReelStationWireCount.lean) proves
  `one`, `none` and `counts` for every delay and eastern exterior.
