# An earlier gate chooses between two stored instructions

For each possible number of ones in a finite input word, load two
independent commands. Each command is a pair of bits `p,q`. A live
selector combines two further literals `a,b` before any conditional
delay. Its result controls which command reaches the stationary
[Fan receiver](CARRIER29_RIM_DUET_FAN.md) first. On that very trajectory
the receiver gives `p` and the next gate gives `(!p) AND q`.

The Lean theorem
[Route.Table.command](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTable.lean)
uses a finite patch between fixed periodic backgrounds of periods
3,741 and 35. Both the patch and the delay to the first reply grow
linearly with input length for a table holding just the required pairs.
No reply date or input weight is used to load the patch.

## The computed choice

Write `m` for the input length and `h` for its number of ones. The
eastern operand has `68m` ones, 300 copies of the input and `38m` zeroes
in carrier slot order. The 406 slots per input bit preserve phase.
They produce a lag of

```
K = 150 (46m + 2h)
```

Each lag unit is 29 ticks. The selector, table and input occupy
separate parts of the initial row. The first physical gate is low
on every earlier test. At tick `1025+29K` it gives `a`. The
[763-ray command](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeLogicGates.lean)
then combines that live flag with `b`. At tick `2043+29K` its output
flag is `F = (!a) AND b`. This instant is identical for every setting
of the two selector literals. The flag's complementary raw contact is
at `21291+29K`.

| Raw selector section | Rays | Nominal ticks | Effect |
| --- | ---: | ---: | --- |
| Two pads and the first Fan gate | 2,075 | 1,464 | Generate the flag for a |
| Command | 763 | 573 | Compute F |
| 150 successive uses | 72,150 | 51,600 | Add 150 lag units if F |
| Release | 199 | 144 | Restore a pulse |
| Three passive pads | 2,145 | 1,464 | Restore table phase |

The [direct word layout](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteStock.lean)
has width 77,332 and nominal duration 55,245 ticks. Its constant spatial
translation of 22,087 places the reply at the original Fan sites.
The western table starts with `46m` padding commands. Every command
uses four cells holding `p,q,!p,!q`. Together they decrease the spatial
address difference by 150 lag units, independent of their contents.
The incoming lag `K+150F` therefore meets the stationary receiver at
command number `2h+F` of the actual table, counting from zero.

## What can be observed

[Route.Table.answerAt](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTable.lean)
determines the first occurrence of either of two local words from
the initial tick. The reply time is

```
T = 56,270 + 14,964 (46m + 2h + F)
```

| When | Fixed sites | Meaning |
| --- | --- | --- |
| T | −480 through −468 | First local reply, with p at −469 |
| T + 445 | −606 | Complement of p at the new marker |
| T + 2,639 | −1,571 | Result of the next test, (!p) AND q |

The time expression is a theorem about the observation. The detector
only looks for the two words. The second and third observations use
times relative to the first hit. Inverting one initial trigger site
disables both words forever. [RouteGuard](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteGuard.lean)
checks slot boundaries across the whole phase cycle.
[RouteCover](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteCover.lean)
and [RouteFirst](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteFirst.lean)
exclude premature observations during startup.

The [diagnostic theorem](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteBranch.lean)
also treats a separate run in which the single raw gate at site
`21618+29K` is inverted after observing tick `1025+29K`. The old lag,
the western instructions and every other cell at that instant are
unchanged. The new flag is `a AND b`. When `b=1` the intervention
switches the selected instruction. Taking the diagnostic bit false
gives the original unmodified orbit.

## Reuse and limits

[Route.Selected](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteSelect.lean)
gives a live marker at relative lag zero on either path. Its conditional
charge leaves the complete remaining stock in its initial phase, with
relative lag exactly `p`. A shorter
[75-use version](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteMux.lean)
chooses one literal from either of two consecutive complementary
pairs. An independent [balanced continuation](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRoute.lean)
uses a flag `r` times, inverts it, uses it `r` more times and inverts
again. The flag survives. The total added lag is exactly `r` for either
input.

The two arms reach the receiver at different absolute dates. The wave
eventually traverses all table cells, including the unselected ones.
The current construction establishes selection at the physical receiver
and a subsequent conditional action. It does not give a reusable program
counter, unbounded conditional jumps or a universal halting criterion.

The [word replay](CARRIER29_RIM_DUET_BUS.md) tests how far the selected
bit can travel while acting on further independent operands.
A [tree of selectors](CARRIER29_RIM_DUET_TREE.md) tests whether a
selected branch can set the next address of a fixed receiver.

## Replay

Build the [accelerated runner](../orbits/README.md) and use these commands
from the repository root.

```sh
make orbit_fast
python -m research.general.lamp_stop.carrier29_rim_duet_route '' 0 1 01 11
python -m research.general.lamp_stop.carrier29_rim_duet_route '' 0 1 01 11 --edit
python -m research.general.lamp_stop.carrier29_rim_duet_route 1 0 1 11 00 10 01
RULE30_ROUTE_WIDE=1 python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_route
```

The first two runs select commands 1 and 0. Their first replies occur at
ticks 71,234 and 56,270. The nonempty input selects command 3 and replies
at tick 789,506. The [replay code](carrier29_rim_duet_route.py) uses a
length bound for scanning both words and checks the physical selector,
raw contact and following gate on the corresponding orbit.
