# Two persistent inputs and a one-way transfer

Two cells in a Rule 30 initial row set the speeds of two ends of a
pulse train. The first part of the run uses input `b` repeatedly while
keeping input `a` available. A fixed record then transfers control to
`a`. Every later record keeps the contribution from `b`.

The [earlier joint record](TWIN_JOINT.md) adds each bit once. Here the
effects can grow independently, by `a × j` and `b × k`, for arbitrarily
large `j` and `k`. The switch position `k` is in the initial layout.
All `j` occur on that same orbit.

## Layout and exact counts

At tick `t`, ray `i` means site `t − i`. At tick zero, the complements
of `a` and `b` occupy sites −28 and −11 respectively. The rest of the
row is common for a given `k`. At tick 13 a header of 46 rays exposes
the following records.

| Record | Width in rays | Forward gain | Rear gain | Controls still distinct |
| --- | ---: | ---: | ---: | --- |
| First, repeated k times | 2,932 | 132 | 22 + b | a and b |
| Transfer, once | 1,254 | 57 | 10 | a |
| Second, repeated forever | 3,493 | 159 + a | 30 | a |

A cut after `j` second records has its last ray at `r`. The two counts
measure the numbers of whole periods in opposite directions from tick 13.

```text
r = 45 + 2932 k + 1254 + 3493 j
F = 132 k + 57 + (159 + a) j
R = (22 + b) k + 10 + 30 j
```

At `k = j = 1` the cells at the two input sites give the four outcomes below.

| a | b | First F | First R | Final F | Final R |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 132 | 22 | 348 | 62 |
| 0 | 1 | 132 | 23 | 348 | 63 |
| 1 | 0 | 132 | 22 | 349 | 62 |
| 1 | 1 | 132 | 23 | 349 | 63 |

The eastern exterior is blank. The western exterior at tick zero is the
same literal period of 3,493 rays after the finite header, first records
and transfer for every choice of parameters. The proof also covers any
finite prefix followed by arbitrary stock. Omitting the transfer gives a
different initial row on which both controls remain distinct indefinitely,
with a literal period of 2,932 rays starting at ray 2,978.

## What the markers certify

The pulse is `020212121210212` in the inverse direction. The forward
trace uses its reverse. Each trit describes the two cells at the cut.
The outer cell being high gives trit 2. Otherwise the next cell gives
trit 0 or 1. The first trit departing from the expected pulse and the
following marker determine the endpoint uniquely.

| Endpoint | Marker for zero | Marker for one |
| --- | --- | --- |
| First front | `012120200` | `021201212` |
| First rear | `020212121210020202` | `02021212121002122221212` |
| Transferred front | `012200212` | `012201212` |
| Transferred rear | `2221022102020002121212` | Same marker |

First rear markers agree with the first twelve pulse trits. Their next
trit is 0 where a full pulse would have 2. The transfer merges those
markers while retaining the different numbers of completed periods.

## What the probes do

For positive `k` and `j`, two prescribed samples on ray `r` give the
following bits on the unedited orbit. The sample site is the tick minus `r`.

| Tick | Bit |
| --- | --- |
| `13 + 15 (132 k + 57 + 159 j)` | a |
| `13 + 2^(r+1) − (15 (22 k + 10 + 30 j) + 1)` | 1 − b |

The second date is exponential. The [replay](bobbin_relay_rail_twin_stage.py)
uses a parallel inverse sweep on the tick-13 row for that endpoint and
the fast forward runner for the other. It verifies the full markers at
the chosen cuts without consulting the input bits.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_stage -k 2 -j 3
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_twin_stage.py
```

These are scheduled moving samples. The construction has one switch,
preplaced in the row. Renewing both controls from the resulting counts,
returning to the first stage, and producing an intrinsic local halt alarm
remain open.

## Lean results

- [Four-trit launch](../../../Rule30/BobbinRelayRailTwinPrimed.lean)
  allows the first front to start with only four common incoming trits.
- [Two one-cell inputs](../../../Rule30/BobbinRelayRailTwinStageBoot.lean)
  produces all four starting combinations and the same supplied stock.
- [First stage](../../../Rule30/BobbinRelayRailTwinStageRun.lean)
  proves persistent controls, both gains and the first-stage samples.
- [Transfer](../../../Rule30/BobbinRelayRailTwinStageTurnStart.lean)
  establishes the common rear marker and the two surviving front markers.
- [Proof of both scheduled reads](../../../Rule30/BobbinRelayRailTwinStageTurnRead.lean)
  interprets the two markers as physical values of Rule 30.
- [Two-stage result](../../../Rule30/BobbinRelayRailTwinStageTurnRun.lean)
  proves the formulas for arbitrary `k` and `j`, a common raw periodic
  exterior, independent input sites and both physical read dates.
