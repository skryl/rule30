# An unknown first arrival controls another physical instruction

One fixed Rule 30 receiver can report a table entry without being given
the arrival date. The address is the number of ones in an input word.
Each entry holds two bits `a,b`. The first local answer gives `a`. Exactly
2,639 ticks later another fixed site contains `(!a) AND b`. A single
diagnostic inversion of site `−469` at the first answer changes that
result to `a AND b`. The unmodified computation runs on one orbit.

The two [receiver words](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanAnswer.lean)
are read in increasing physical site order.

| Answer | Sites | Word |
| --- | --- | --- |
| One | −480 through −469 | `010111000011` |
| Zero | −480 through −468 | `0111001100101` |

The first occurrence of either word determines the answer. Both avoid
every earlier tick. When a single initial control bit disables the input,
neither occurs at any time. No claim is made about later occurrences
after the first answer. Site `−469` carries the answer bit. The subsequent
gate at `−1571` is a timed observation relative to this first event.

## The reusable cell

Let `Q` be the period-29 quiet carrier and `k` an incoming lag in whole
periods. On a cell's entry row, ray `n` denotes the physical cell at
`−n`. At tick `t` that ray is at `t−n`. The
[3741-ray cell](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanTile.lean)
always occupies the same space and starts in the same clock phase.
It stores one Boolean literal `b`.

| Section | Width | Nominal ticks | Effect |
| --- | ---: | ---: | --- |
| Two neutral pads | 1,430 | 976 | Extend the active word |
| [Fan gate](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanTransfer.lean) | 645 | 488 | Generate the live flag |
| [Charge](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanPay.lean) | 951 | 687 | Add one period exactly on a true flag |
| Neutral pad | 715 | 488 | Restore the initial clock phase |

For every `0 ≤ j ≤ k`, the actual raw site on ray `n+1492` at age
`1019+29j` contains `[j=k] AND b`. Earlier tests are low and keep the
next marker dormant. On departure, this site controls the next complete
[pair flag](CARRIER29_PAIR.md) 445 ticks later. A diagnostic changing
that site alone inverts the flag at the same date for either literal.
The flag controls the charge, so the output lag of the cell is
`k+91+b` on the original time axis. The [next cell](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanFlow.lean)
receives an ordinary Q arrival.

Any finite prefix of literal cells may be followed by the same true
cell repeated forever. The all-true extension has spatial period 3,741.
At the east the period is 35. Both phases are fixed. [FanStock](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanStock.lean)
proves the recurrence for every cell index, including the infinite
tail. Each operation uses fresh space.

## How a cell reaches the fixed receiver

Number the cells from zero and write `v(i)` for their literals. At
startup tick six the first lag is `K`. Set

```
lag(j)     = sum of 91+v(i) over i<j
address(j) = sum of 38−v(i) over i<j
```

Their sum is `129j`. The contact site in cell `j` is
`−469 + 29(K−address(j))`. A cell with `K=address(j)` therefore
reaches the fixed receiver at `1025+3741j`. Assigning this site to
the data uses no time-dependent input.

[FanMark](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanMark.lean)
and [FanNegative](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanNegative.lean)
exclude the two reply words from all quiet cell pairs and every
clock phase. To exclude earlier hits between test epochs,
[FanCuts](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanCuts.lean)
uses three intermediate cuts in the second pad.
[FanRace](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanRace.lean)
extends exact quiet agreement by light cones. The last 43 ticks
are checked separately from the active trit prefix.
[FanFirst](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanFirst.lean)
assembles this for every earlier tick, starting at initialization.

## What the next instruction receives

At the first answer, call the current row `x`. After 1,620 more
ticks on that orbit, the register at ray 2,718 relative to `x` has
lag exactly `a`. All the unused cells are in their original phase.
The full [restart theorem](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanRestart.lean)
also covers the one-site diagnostic. The altered run supplies
lag `!a` with the *identical* remaining stock.

The next literal is `b`. After a further 1,019 ticks its first test
is `(!a) AND b`. This gives the fixed-site [instruction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanCommand.lean)
at `−1571`. If the fresh lag is one, the later departure still adds
the charge selected by `b`. The first gate changes the new lag and
the first test. It does not rewrite the next literal.

## Table layout and limits

The [table construction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanMemory.lean)
stores each command as four cells `a,b,!a,!b`. Each group increases
the address by 150. An input of length `m` uses 203 ordinary counter
slots per bit. The slot list consists of `34m` ones, 150 copies of
the input and `19m` zeroes. The western cells begin with `23m`
copies of the command `11` and then hold the table. The first lag is
`150(23m+weight(input))`. Consequently the first reply comes from
the command at index `weight(input)`. No popcount is used to prepare
the row. For a table covering all possible addresses the explicit
initial patch has size linear in the input length plus the table size.

The [plain version](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeFanBoard.lean)
uses only repeated true cells. It takes `25m` ones, 37 copies of
the input and `141m` zeroes. It reports at
`1025+3741(93m+weight(input))`. In both versions the single
initial control pin determines whether any answer ever arrives.
The address and subsequent gate values are computed. This gives no
criterion for halting of an arbitrary simulated program.

## Accelerated replays

Build `orbit_fast` and run the following from the repository root.

```sh
python -m research.general.lamp_stop.carrier29_rim_duet_fan 0 01 11
python -m research.general.lamp_stop.carrier29_rim_duet_fan 1 01 11
python -m research.general.lamp_stop.carrier29_rim_duet_fan '' 01 --edit
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_fan
RULE30_FAN_WIDE=1 python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_fan
```

The first two commands use the same table. Their first replies are zero
at tick 345,197 and one at tick 360,161. The following site contains one
and zero respectively. The replay scans both receiver words up to an
input-length bound and uses the detected event to sample the fresh lag.
The silence proofs cover all time.

The [two-arm construction](CARRIER29_RIM_DUET_ROUTE.md) adds a live
selector before the table and proves the first-hit timing from
initialization through the longer approach.
