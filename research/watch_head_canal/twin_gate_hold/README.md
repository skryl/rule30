# Hold a generated request for any number of clock laps

A [Twin Gate Rail](../twin_gate_rail/README.md) packet naturally
raises **site 6** one lap before the first 01 at sites 0 and 1.
Three scheduled low assignments can hold that request at the same
position for any number of additional laps, including forever.
Stop the assignments and the stationary alarm sees **1001 at site −3**
exactly 21 ticks later if the request was pending.

The sender, arrival and initial high at site 6 are ordinary Rule 30.
The hold is an external control. Its schedule is fixed in advance
and never reads the sender, its location or the returning bit.
This extends the [single deferral](../meter_thirteen_link/README.md)
to repeated deferrals on one receiver. It leaves open whether a
running queue can supply the controls itself.

## Try it

Install the same four inputs and distance n as on Twin Gate Rail.
The source is at D = 984 + 533n. The control schedule starts on
the initial row. Read the cells before each assignment.

| Tick in lap k | Assignment for k below the release lap m |
| --- | --- |
| 13k | Set site 6 low |
| 13k+6 | Set sites 10 and 11 low |

All other updates are ordinary Rule 30. The schedule ends before
the first assignment of lap m. Use m = 0 for the unedited run.

For n = 0, choose m = 300 to align both positive dates.

| Input | First request lap | Unedited alarm | Deferrals | Alarm with m = 300 |
| --- | ---: | ---: | ---: | ---: |
| 00 or 11 | 263 | 3440 | 37 | 3921 |
| 10 | 264 | 3453 | 36 | 3921 |
| 01 | Never | Never | 0 | Never |

For general n add 129n to the first request lap. If that lap is r,
site 6 first reads high at tick 13r. Let j = max(m,r). The first
01 is at 13j+13, the first 1001 at 13j+21. On the endless input 01
every scheduled low already holds, so every cell of every row is
unchanged. Keeping the schedule active forever keeps the alarm quiet
on all four inputs. In that case the value sampled at site 6 every
13 ticks stays high forever once a request arrives.

## The nine stored bits

At the start of every pending lap, sites 1 through 9 contain
`0x16e`, low bit first. Clearing site 6 makes it `0x14e`.
Six ticks later those nine cells hold `0x0db`. Clearing sites 10
and 11 extends that word by two zeros. After seven further ticks
the nine cells again contain `0x16e`, including the high at site 6.
The proof accepts arbitrary higher cells on every repetition.
No assignment ever sets a bit high.

The [local transition](../../../Rule30/WatchHeadCanalTwinGateHold.lean)
and [loop](../../../Rule30/WatchHeadCanalTwinGateHoldLoop.lean) establish
regeneration, silence during the hold and the release alarm.
[Incoming](../../../Rule30/WatchHeadCanalTwinGateHoldIncoming.lean)
and [Source](../../../Rule30/WatchHeadCanalTwinGateHoldSource.lean) show
why no control changes any earlier row.
[Result](../../../Rule30/WatchHeadCanalTwinGateHoldResult.lean) proves the
sampled memory, permanent hold and arbitrary finite release.

```sh
make orbit_fast
python -m research watch_head_canal_twin_gate_hold
python -m research watch_head_canal_twin_gate_hold --release 300
python -m research watch_head_canal_twin_gate_hold 10 --n 2 --release 600
python -m unittest discover -s tests -p test_watch_head_canal_twin_gate_hold.py
python -m research watch_head_canal_twin_gate_hold --lean | cmp - Rule30/WatchHeadCanalTwinGateHoldTable.lean
lake build Rule30.WatchHeadCanalTwinGateHoldResult
```

The replay converts the fixed assignments to effective flips for the
orbit runner and checks each flip against the measured pre-edit cell.
