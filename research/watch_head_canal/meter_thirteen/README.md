# One-bit, 13-tick receiver

A low at site +1 on a singleton command keeps a two-command queue
running. A high sends the queue through `1 → 10 → 0 → ε`. Its very
first empty command coincides with the first vertical `00100` at
the occupancy cell, site −11. Checking that single column on every
tick requires no launch counter, timing estimate or tape decoder.

The [26-tick Meter](../meter/README.md) used a guarded port
at +5. This receiver uses a different layout and only one bit at
the instant of release.

## What the receiver needs

Site 0 is the local origin. Start with the [Canal](../overview/README.md)
background at and west of site 0 at phase 11. At startup either
site +1 is high, or sites +1 through +5 contain one of `01110`,
`01101`, `01111` in increasing site order. These are packed values
14, 22, 30 with the lowest address in the low bit. A normal continuation
of the Canal gives 22. Every higher cell is free. Alternatively, start at
phase 10 with **all** positive sites free. Fourteen ticks without `01`
on sites 0 and +1 guarantee [admission](../../../Rule30/WatchHeadCanalMeterThirteenSync.lean)
at that time.

At each singleton command the receiver consumes a one and appends
a one followed by the complement of site +1. A zero head appends
nothing. A pair command just removes the head. Site −11 means occupied,
−7 means pair, −6 is head and −2 is the second bit. The pair indicator
selects the time to the next command, six ticks for a pair and seven
for a singleton.

| Relative tick | Low at +1 | High at +1 |
| ---: | --- | --- |
| 0 | `1` appends `11` | `1` appends `10` |
| 7 | `11` | `10` |
| 13 | `1` and another contact | `0` appends nothing |
| 20 | Depends on next contact | Empty, first `00100` ends at −11 |
| 61 | Depends on later contacts | First `00` ends at −26 |

[The low transition](../../../Rule30/WatchHeadCanalMeterThirteenFlow.lean)
also rules out all intervening `01` hits. Any first `01` thus
occurs on a singleton contact. [The high transition](../../../Rule30/WatchHeadCanalMeterThirteenFire.lean)
requires only the intact half-line and site +1 high. Sites +2 onward
may contain anything. The [pair reread](../../../Rule30/WatchHeadCanalMeterThirteenRead.lean)
depends on −2 and the intact field through −3, with −1 and every
higher site free. Setting just the stored bit on a separate copy
selects the next head six ticks later. The corresponding field is
`Meter.PairInput` at phase 31 modulo 13, or phase 5.

[The indefinite alternative](../../../Rule30/WatchHeadCanalMeterThirteenVerdict.lean)
holds for every admitted row. Either the queue cycles forever with
neither alarm or there is a first release lap j. Up to their first
missed high the two columns follow the exact rhythms
`1010010100111` at −11 and `1011101101010` at −26. Their first
departures occur at 13j + 20 and 13j + 61. The theorem makes no
uniqueness claim about later patterns after the drain.

## One unedited orbit

Place the [Anthem](../anthem/README.md) source 11 + 13n links
east of this receiver, 41 sites per link. On input one the source
generates a mark. The first `01` arrives at tick 2860 + 1677n, after
220 + 129n complete live laps. For n = 0 the two alarms arrive at
2880 and 2921. On input zero both clocks remain live forever.
[The source proof](../../../Rule30/WatchHeadCanalMeterThirteenSource.lean)
also checks all 64 assignments to the six Anthem diagnostic sites.
Only the all-high assignment releases the queue.

The source continues growing after its mark. The empty queue is
the receiver. This example detects a particular marked command,
not arbitrary source exhaustion. The finite diagnostic edits test
causality on separate copies. Neither unedited run uses them.
The open problem is a general sender that first presents this
request exactly when an arbitrary simulated program halts.
Unbounded waiting alone does not supply that sender or unbounded
storage in the receiver.

## Replay

```sh
python -m research watch_head_canal_meter_thirteen --extension 1 --lap 27
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen.py
python -m research watch_head_canal_meter_thirteen --lean | diff - Rule30/WatchHeadCanalMeterThirteenTable.lean
lake build Rule30.WatchHeadCanalMeterThirteenResult
```

The replay samples raw cells using the fast orbit runner when available.
It shows the two unedited runs first and tests the two ports separately
on copies of the quiet orbit. The [last theorems](../../../Rule30/WatchHeadCanalMeterThirteenResult.lean)
cover those copies for every lap. The low-active pair test changes
an internal cell, so it bypasses the normal entrance timing condition.
