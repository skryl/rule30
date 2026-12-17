# Meter · a stationary queue in the Canal

**One Rule 30 orbit keeps writing and rereading a pair forever.**
A second orbit with just one input cell changed sends a packet from a
growing Queue. That packet changes the stationary queue's next write,
drains it and breaks a local clock. The detector is simply two
consecutive lows at **site −26**.

The number of completed laps before the changed write is unbounded
as we increase the sender's distance. Even at one fixed distance the
quiet orbit admits a release at either command of **every** lap in a
separate intervention test. The moving sender still emits its packet
at a fixed source time. A sender that emits exactly on an arbitrary
cyclic-tag halt remains open.

## Four cells show the entire queue

The receiver occupies the ordinary [Canal](../overview/README.md)
medium. Positions are fixed throughout the computation.

| Site | Meaning |
|---:|---|
| −13 | High when the queue is occupied |
| −12 | High when a second symbol is present |
| −7 | First symbol, if occupied |
| −2 | Second symbol, if present |
| +5 | Data for the next append |
| −26 | Oscillator and halt detector |

Every command removes the head. On a singleton one it also appends
one followed by the bit at +5. A singleton command lasts 19 ticks.
A pair command lasts 7 ticks. Site −12 selects the interval. The
waiting loop is `1 → 11 → 1`. A low at +5 changes the path to
`1 → 10 → 0 → ε`. The second bit appears literally at −2 and
becomes the head at −7. Changing just that stored bit on a comparison
copy flips the next head in **both directions**.

The oscillator reads `0111011010101` from startup. In the ordinary
rhythm every zero is isolated. After the last pair drains, an expected
high is missing. This completes the first `00` exactly 28 ticks after
the empty command. A detector needs neither the command schedule nor
any of the five queue sites.

## One ordinary run

Put the [Anthem](../anthem/README.md) sender 25 Canal links
east of the receiver. Through site 1025 use the usual period-533
medium at the sender's phase zero. Install `0x1f5cba9268729c` from
site 1026, low bit first, then zeros forever. For the quiet input
clear only site 1074. The rules are `1` and `11`, with a mark at a
high head in the second phase. The positive input is a singleton one.
The first ordinary append supplies the head of the marked command.

| Tick | Event on the marked input |
|---:|---|
| 18 | The generated one is read by the moving Queue |
| 118, 254 | Two more generated pairs are present |
| 1441 | The standard packet appears at the sender |
| 4537 | The packet arrives at site 41 |
| 4654 | After 179 laps, +5 is low. The receiver writes 10 |
| 4673 | The queue reads 10 |
| 4680 | The generated zero is now the head |
| 4699 | The queue is empty |
| 4727 | First 00 at site −26 |

For extension number n use 25 + 26n links, moving the finite patch
and input switch with the sender. The receiver stays put. Each
extension adds 129 complete laps and delays the release by 3,354
ticks. The positive source continues to grow. The event being
detected is a particular **mark**, and the empty queue is the
receiver. The negative source empties while the receiver stays live.

The [six-bit comparison](../../../Rule30/WatchHeadCanalMeterSource.lean)
also checks the moving input and five generated sites on separate
copies. Only six highs produce the alarm. On each other assignment
the queue at the receiving station remains active forever.

## Two ways in

These specifications use the [Canal field](../../../Rule30/WatchHeadCanalWall.lean).
At phase p, site −i equals `ground p i`. Eastern words are packed
with the lowest site in the low bit.

**Singleton contact.** On tick 26j, require the field through 0
at phase 12. Sites 1 through 7 equal `0x33` on an ordinary contact
and `0x23` on a release. Only site 5 differs. For either setting all
cells from 8 eastward are free. On release even site 7 is free.
The operand at 5 becomes the stored bit at −2 after 19 ticks and
the head at −7 after 26. On low the first empty command is at +45
and the first double low is at +73, given the waiting history.

**Pair contact.** On tick 26j + 19 require the field through −3
at phase 5. Site −2 is the second bit. The entire suffix from
site −1 eastward is free, including the original write site. The
stored value becomes the head after seven ticks. A low at −2 now
forces emptiness at +26 and the first double low at +54, given the
prior clock history. An intervention at this point changes the
pair after the original append.

On the quiet input, either intervention works for every j, on a
fresh copy each time. No intervention occurs in either ordinary
run. On the positive input, restoring high at +5 on the release
tick instead changes the actual prefix at sites 1 through 11 from
`0x523` to `0x533`. That longer prefix enters a closed silent set
one tick later. The queue keeps running forever. Restoring the
second bit alone proves recovery of the next head only.

## Verify

The [receiver](../../../Rule30/WatchHeadCanalMeter.lean) defines the
four-site tape, next command and oscillator. The
[checks](../../../Rule30/WatchHeadCanalMeterCheck.lean) examine both possible
incoming bits on each tick. The
[write proof](../../../Rule30/WatchHeadCanalMeterWrite.lean) verifies both
control settings and both reread settings. The
[alarm](../../../Rule30/WatchHeadCanalMeterAlarm.lean) follows from a low
stored bit. The [loop](../../../Rule30/WatchHeadCanalMeterLoop.lean) and
[lock](../../../Rule30/WatchHeadCanalMeterLock.lean) cover infinite time.
The [trigger](../../../Rule30/WatchHeadCanalMeterTrigger.lean) connects any
suitably aligned incoming packet. The
[result](../../../Rule30/WatchHeadCanalMeterResult.lean) connects the actual
growing sender.

```sh
make orbit_fast
python -m research watch_head_canal_meter --extension 0 --lap 5
python -m research watch_head_canal_meter --lean | diff - Rule30/WatchHeadCanalMeterTable.lean
python -m unittest discover -s tests -p 'test_watch_head_canal_meter.py'
lake build Rule30.WatchHeadCanalMeterResult
```

The replay samples finite time windows with the fastest available
runner. The claims about all future ticks come from the proofs.
