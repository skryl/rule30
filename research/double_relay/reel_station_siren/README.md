# A four-cell flag that retries after a physical loss

The [stationary NAND register](../reel_station/README.md) can send
the literal [Siren](../../compass/siren/README.md) alphabet. **0110** returns as
0110 at a second fixed port. Both ordinary symbols are rejected.
A single-cell loss during transmission changes the returning state,
which generates a new 0110 two rounds later. The same western program
runs throughout, including the unedited case.

## One orbit

Set ABC to 111 and supply only ones. ABC occupy sites 3, 7 and 4.
The ordinary orbit follows 111 → 011 → 101 → 111. Each round takes
12,228 ticks. With T the round start, read the sender at T + 102 in
order −42, −43, −44, −45. Read the receiver at T + 12,205 in order
20, 21, 22, 23.

| ABC | Sent | Received | Next ABC | Alarm |
|---|---|---|---|---|
| 111 | 0110 | 0110 | 011 | Yes |
| 011 | 0000 | 1000 | 101 | No |
| 101 | 1000 | 0100 | 111 | No |

The 0110 test also works for every initial triple and arbitrary streams
of C values. [Siren](../../../Rule30/DoubleRelayReelStationSiren.lean) proves
the raw send and receive equivalence directly from the Holly packets.
The all-high stream supplies recurrence, with an eventually periodic
west by Station.Live.periodic. The eastern continuation is free.

## Erasure and recovery

At a 111 visit the generated flag already appears at T + 75 on
sites −32 through −29. At T + 102 the normal row has 0110 on the
sender. **Clear site −43 alone**, leaving 0010 in sender order. The
intervention takes place 90 ticks after the NAND contact. No receiver
command changes.

| Tick from T | Physical effect of the loss |
|---:|---|
| 103 | Site −43 becomes high, where an intact packet would give low |
| 114 | Eleven sites from −54 hold little-endian 352 |
| 270 | Twenty-three sites from −126 hold 28976 |
| 910 | The launch carries Holly phase 6, suppressing the fixed alarm |
| 12,205 | The receiver reads 1000 |
| 12,228 | The next ABC are 101, and every unused western cell survives |
| 24,456 | The register again contains 111 |
| 24,558 | A new literal 0110 reaches the sender |
| 36,661 | That flag arrives intact if left alone |

[Loss](../../../Rule30/DoubleRelayReelStationSirenLoss.lean) checks all eastern
continuations. Only one site of the unused western region can even be
reached by the edit in the first twelve ticks. Both choices of the
unknown neighbor give the same value there.
[Recover](../../../Rule30/DoubleRelayReelStationSirenRecover.lean) follows the
switched launch to the actual receiver and the regenerated input.

## No clock at the detector

The original stationary detectors work unchanged. One compares a
4,580-site word beginning at −4946. The other slides a 4,096-tick word
along **site −851**. Both start exactly at T + 910 for each successful
flag and nowhere else. This reports the in-flight phase before the
final receipt. The receiver itself does not trigger the earlier alarm.
Testing the temporal word requires another 4,095 samples.

[Attempt](../../../Rule30/DoubleRelayReelStationSirenAttempt.lean) and
[Course](../../../Rule30/DoubleRelayReelStationSirenCourse.lean) cover every
start time, including windows spanning changes. A successful attempt
takes 36,684 ticks to regenerate 111. A damaged attempt takes 24,456.
[Edit](../../../Rule30/DoubleRelayReelStationSirenEdit.lean) proves exactly which
Rule 30 updates differ from ordinary evolution for any set of damaged
attempts. Every fault clears a real one. Without faults the history
equals the raw orbit at every site and tick.

[Repeat](../../../Rule30/DoubleRelayReelStationSirenRepeat.lean) proves that
every alarm corresponds to a received 0110 and conversely. After m
consecutive losses followed by ordinary evolution, all starts are

```
24,456 m + 36,684 k + 910     for k = 0, 1, 2, ...
```

The erasures are counterfactual interventions. Retransmission is
autonomous. The register is bounded. A physical connection from
arbitrary growing Queue data to these sender sites remains open.

## Replay

```sh
make orbit_fast preload_fast
lake build Rule30.DoubleRelayReelStationSirenRepeat
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station_siren.py'
python3 -m research double_relay_reel_station_siren 6
python3 -m research double_relay_reel_station_siren 6 --lost 0
python3 -m research double_relay_reel_station_siren 6 --lost 0 1
```

The same six-round seed gives starts 910 and 37,594 without changes,
25,366 and 62,050 after one erasure, and 49,822 after two. The replay
samples all 73,368 ticks of the fixed column in one cone per case,
checks the spatial word at each candidate and verifies the physical
symbols and returned register. The indices after `--lost` count real
transmissions starting at zero.
