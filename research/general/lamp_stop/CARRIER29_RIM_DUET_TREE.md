# Successive choices at a fixed receiver

A [Route selector](CARRIER29_RIM_DUET_ROUTE.md) computes
`(!a) AND b` from two literal bits. A complete binary tree of these
selectors can put a second such decision between the first selector
and the [two-word receiver](CARRIER29_RIM_DUET_FAN.md).

The [layout proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeProgram.lean)
covers arbitrary finite depths. The [physical proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeAnswer.lean)
now covers every such tree, with the same stationary detector. The
independent replays below cover depths one and two.

## Read the answer

Starting at tick zero, watch sites −480 through −468. Stop on the
first occurrence of either pattern, aligned at −480.

| Word | Answer |
| --- | --- |
| `0111001100101` | 0 |
| `010111000011` | 1 |

The detector needs no time, depth, path or intermediate bit. In
the examples, `01` sends the computation to the right child.
All other two-bit commands select the left child. Load four leaf
values `0110` and three commands in breadth-first order. The
[accelerated replay](carrier29_rim_duet_tree.py) checks both words
at every earlier tick.

| Root | Left | Right | Leaf | First tick | Answer |
| --- | --- | --- | ---: | ---: | ---: |
| 00 | 00 | 01 | 0 | 553,736 | 0 |
| 00 | 01 | 01 | 1 | 561,218 | 1 |
| 01 | 01 | 00 | 2 | 707,494 | 1 |
| 01 | 01 | 01 | 3 | 714,976 | 0 |

All four runs use ordinary Rule 30. Each initial bit is a constant,
a copy of an input bit or its complement. The installer lays out
both subtrees without evaluating a branch.

## Why a single detector suffices

Measure space in rays, where ray `n` is site `t−n` at tick `t`.
A leaf is a 3,741-ray Fan tile carrying a bit followed by a tile
carrying its complement. Together they cost 7,482 rays and 5,307
ticks. The difference is 75 cycles of 29 ticks.

Suppose either child costs `W` rays and `T` ticks, with
`W−T = 29r`. A node begins with a selector charging `r` periods
of delay exactly when its output is high. The left child follows.
The right child begins `W` rays after the left child. On the high
branch it arrives `29r+T = W` ticks later. Translating by the same
amount in time and ray number leaves the physical site unchanged.
This identity repeats at every level.

The incoming signal also travels through the unselected child.
After both children, two further selectors use the same `r` and
the literal pairs `a,!b` and `!a,1`. Exactly one of the three
selectors charges. This fixes the entire subtree cost independently
of its contents. A final neutral panel makes the displacement a
multiple of 29 again.

[Tree](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTree.lean)
proves the cost formula and the ordering of leaf dates.
[Phase](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreePhase.lean)
aligns the reply at the same sites for every depth.
[Exterior](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeExterior.lean)
aligns the last panel so the 3,741-site western background and
35-site eastern background have fixed absolute phases.

## Why this is the first answer

The incoming pulse actually traverses the earlier instructions. A
later arrival at a different instruction could be at the same
physical site. The proof must rule out both reply patterns at every
earlier tick.

The [token sequence](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeTape.lean)
passes the pulse from one token to the next. The [speed bound](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeSlope.lean)
tells how far ahead a receiver aligned with the selected leaf must
be while an earlier token is active. In this region, [the active
and disabled runs agree](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeCover.lean)
wherever the comparison still lies inside a selector. A separate
timing bound covers each earlier literal. The [disabled run](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeBlank.lean)
excludes both words. [Induction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeRead.lean)
then excludes every earlier test on the enabled board.

[The two installations](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteTreeRow.lean)
differ at just one trigger cell. With it enabled, the predicted
pattern appears at the selected date and site −469 contains the answer.
With it disabled, the detector remains silent forever. The receiver
need only wait for the first matching word.

## Check the role of the intermediate cells

A separate experiment keeps the fourth board unchanged at initialization.
The replay inverts the first live cell at site 211,620 after tick 21,702,
the second at site 11,797 after tick 677,073, or neither. If the first
cell was inverted, the second reached site 11,797 at tick 523,315 instead.
The edits are diagnostic interventions.

| Inverted levels | Leaf | Answer |
| --- | ---: | ---: |
| None | 3 | 0 |
| First | 1 | 1 |
| Second | 2 | 1 |
| Both | 0 | 0 |

## What remains

The program occupies 153,758 rays at depth one and 2,427,068 at
depth two before exterior alignment. Its size grows exponentially.
Selection controls the first arrival at a physical site. It does
not prevent later visits to other branches. The program supplies
both subtrees in advance. An interpreter that rewrites data and
reuses the same instructions indefinitely is still missing.

~~~sh
make orbit_fast
python3 -m research.general.lamp_stop.carrier29_rim_duet_tree 0110 01 01 01
python3 -m research.general.lamp_stop.carrier29_rim_duet_tree 0110 01 01 01 --edit 0
RULE30_TREE_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_tree
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeAnswer
~~~
