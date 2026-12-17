# Two live children on one Refrain pass

The [Refrain](../reel_station_refrain/README.md) sender produces
**01100110** on eight adjacent sites. Both halves participate in the
stationary return. Erasing one chosen bit of either child suppresses
the current alarm. **Erasing both restores it.** Only an erasure in
the second child alone suppresses every later alarm.

The orbit without erasures is the same positive Refrain run, including
the initial missing flag. Its first five literal queue windows agree
with both the [compact source](../../watch_head_canal/refrain/README.md) and
the [full Siren](../../compass/siren/README.md). At tick 12,322 the last of these
windows is **01100110** at sites −41 through −34. The same word
appears at **12,382** at sites −74 through −67. It reappears on those
eight sites every 12,228 ticks, regardless of the eastern continuation.

## Four physical tests

Choose any k ≥ 0 and let T = 12,228(k+1). At T+154 let a be the
bit at −72 and b the bit at −69. The two probes are in different
child words. In a comparison history a zero denotes erasing that
one at T+154. All earlier cells and all other cells of that row
stay unchanged. Rule 30 then runs without further intervention.

| a b | Eight cells after the test | Phase | Receiver at T+12,205 | ABC at T+12,228 | Current alarm | Later alarms |
|---|---|---:|---|---|---|---|
| 11 | 01100110 | 0 | 0110 | 010 | Yes | All |
| 01 | 01000110 | 5 | 0001 | 010 | No | All |
| 10 | 01100010 | 3 | 0100 | 110 | No | None |
| 00 | 01000010 | 0 | 0110 | 010 | Yes | All |

The four results at T+166 differ even though two cases later merge.
The same four-site receiver at 20 through 23 tests **a = b**.
The A register at site 3 stores **a AND NOT b**. B, C and the entire
western program at the return agree in every case.

Both fixed detectors start exactly at ticks 13,138 + 12,228j for
the following j ≥ 0.

* For j < k, every pass starts an alarm.
* For j = k, an alarm starts exactly when a = b.
* For j > k, an alarm starts exactly when a implies b.

The spatial test reads 4,580 cells from −4946. The column test reads
4,096 consecutive samples at −851. Both statements quantify over
**all ticks**, including windows that cross the intervention.

## How the two sites enter the return

[Joint](../../../Rule30/DoubleRelayReelStationJoint.lean) handles the first
successful launch from 111 and all later launches from 010. The
latter proof checks seven arbitrary extra eastern cells and derives
one of two prefixes at T+23. Ten common spins give the same 24-cell
word at T+153. One tick later the 41 cells from −90 equal the low
bits of 1812516487175, least significant bit first.

[Pin](../../../Rule30/DoubleRelayReelStationJointPin.lean) follows the edited
word into three different Holly flight phases. To prove the remaining
instructions survive, it checks the two boundary cells on a cut
moving east for twelve ticks. [Route](../../../Rule30/DoubleRelayReelStationJointRoute.lean)
proves receipt and register writeback. [Read](../../../Rule30/DoubleRelayReelStationJointRead.lean)
and [Run](../../../Rule30/DoubleRelayReelStationJointRun.lean) establish the
exact detector starts.

This tests one chosen bit per child on the recurrent eight-cell
word. Neither independence of their natural values nor transport
of every earlier queue cell is established. The construction does
not represent an unbounded train.

## Replay

```sh
make orbit_fast preload_fast
lake build Rule30.DoubleRelayReelStationJointRun
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station_joint.py'
python3 -m research double_relay_reel_station_joint 11
python3 -m research double_relay_reel_station_joint 01 -k 2
python3 -m research double_relay_reel_station_joint 10 -k 2
python3 -m research double_relay_reel_station_joint 00 -k 2
```

The replay samples each row before any change on that tick. It
compares the five queue snapshots, the joint packet after twelve
ticks, receiver, returned register and the continuous column on
one physical cone. It checks the spatial test at launch times.
