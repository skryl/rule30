# A first 0110 misses and the next one succeeds

A stationary Rule 30 register sends a literal **0110** at tick 66.
It reaches the receiver as **0100** and produces no alarm. Its return
enables a second **0110** on the very same four sites at tick 12,294.
That one reaches the receiver intact and starts the first fixed alarm
at **13,138**. This is an unedited orbit.

The sender carries a fifth cell next to the four data bits. A high
there lets the alarm through. Raising this cell alone on the first
send makes the detector respond immediately. Lowering it alone on
the second send leaves the entire history silent. Both tests preserve
the actual 0110 at the intervention.

## Installation and receiver

Use the [stationary gate](../reel_station/README.md) with ABC at
sites 3, 7 and 4, initially **a01**. The incoming C stream is one high
then lows forever. Both initial rows share the entire west and any
chosen eastern continuation. Their sole difference is site 3.
[Period](../../../Rule30/DoubleRelayReelStationRefrainPeriod.lean) proves a
common eventually periodic west with the sum of transient and period
at most 2^48912 beyond site −24457. The replay computes finite
prefixes on demand.

The positive input a = 1 follows 101 → 111 → 010 → 010. Write T for a
round start, separated by 12,228 ticks. The [five-cell
sender](../../../Rule30/DoubleRelayReelStationRefrainRead.lean) occupies
sites −28 through −24 at T + 66. The [four-cell receiver](../reel_station_siren/README.md)
occupies 20 through 23 at T + 12,205.

| Initial a | Round | ABC | Send and enable | Received | Alarm start |
|---|---|---|---|---|---|
| 1 | 0 | 101 | 0110 0 | 0100 | None |
| 1 | 1 | 111 | 0110 1 | 0110 | 13,138 |
| 1 | 2 and later | 010 | 0110 1 | 0110 | T + 910 |
| 0 | 0 | 001 | 0011 0 | 1000 | None |
| 0 | 1 | 101 | 0110 0 | 0100 | None |
| 0 | 2 and later | 110 then 100 | 0011 0 | 1000 | None |

The negative control also emits a disabled 0110 once. The gate is
essential. The two equivalent detectors check every tick. The spatial
one compares 4,580 cells from −4946. The temporal one reads 4,096
successive bits of site −851, so its verdict comes 4,095 ticks after
the start. Both identify the in-flight signal before final receipt.

[Run](../../../Rule30/DoubleRelayReelStationRefrainRun.lean) proves all starts.
Its `sameCommands` comparison keeps C high forever. The same initial
101 then also misses once and succeeds at the next round. No change of
command type is required for this behavior.

## Generated data and causal checks

Use the singleton [Canal Refrain source](../../watch_head_canal/refrain/README.md).
Its one marked rule has empty appendant. The full
[Siren](../../compass/siren/README.md) program starts with 1000. The compact program
starts with 1 and writes 0110 on every one. The five positive queues
below agree exactly on the two programs.

| Full pops | Compact pops | Tick | Sites | Raw queue |
|---:|---:|---:|---|---|
| 4 | 1 | 66 | −28…−25 | 0110 |
| 5 | 2 | 12,213 | 11…13 | 110 |
| 6 | 3 | 12,294 | −30…−25 | 100110 |
| 7 | 4 | 12,304 | −34…−26 | 001100110 |
| 8 | 5 | 12,322 | −41…−34 | 01100110 |

[Tape](../../../Rule30/DoubleRelayReelStationRefrainTape.lean) and
[Source](../../../Rule30/DoubleRelayReelStationRefrainSource.lean) prove these
contiguous window equalities. In particular, the surviving **10** lies
directly ahead of the new four generated cells. The first transmitted
one at −27 is reproduced at 11 at tick 12,213, then at 7 at 12,228
and finally at −24 at 12,294. These equalities hold for both inputs.

Each row below describes a separate change of exactly one cell on
the positive orbit. All earlier rows are unchanged.

| Tick | One site to change | Effect on both detectors |
|---:|---|---|
| 66 | −27 or −26 | Silent forever |
| 66 | −24 | Exactly one alarm starting at 910 |
| 12,213 | 11 or 12 | Silent forever |
| 12,294 | −27 or −26 | Silent forever |
| 12,294 | −24 | Silent forever |

Erasing either first one lowers the later head at 11, the returned
register cell at 7 and the second enable. The second literal 0110
still forms. [Refrain](../../../Rule30/DoubleRelayReelStationRefrain.lean),
[Pin](../../../Rule30/DoubleRelayReelStationRefrainPin.lean) and
[Route](../../../Rule30/DoubleRelayReelStationRefrainRoute.lean) verify the
six launch variants. [Veto](../../../Rule30/DoubleRelayReelStationRefrainVeto.lean)
and [Head](../../../Rule30/DoubleRelayReelStationRefrainHead.lean) prove the
effects, including detector windows crossing the intervention.

The last two queues in the table are observed windows. The construction
does not establish causal storage of every bit of both child flags.
After the five snapshots the proved correspondence retains the active
flag at each aligned front. The source queue grows and this bounded
register has no train length. Connecting an arbitrary growing queue
to the two launch classes remains open.

## Verification

```sh
make orbit_fast preload_fast
lake build Rule30.DoubleRelayReelStationRefrainPeriod
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station_refrain.py'
python3 -m research double_relay_reel_station_refrain 1
python3 -m research double_relay_reel_station_refrain 0
python3 -m research double_relay_reel_station_refrain 1 --edit head1
python3 -m research double_relay_reel_station_refrain 1 --busy
```

Each run samples a single Rule 30 cone. Values on an edited tick
are sampled before the change. The source comparison and detector
checks happen after the orbit has been sampled.
