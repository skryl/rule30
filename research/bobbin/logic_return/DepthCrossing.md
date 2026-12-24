# A crossing reveals the next adjacent write

On the [39-cell seed](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch.md),
follow the cell that receives the first answer. A later scan will
cross it. Four cells on this path tell us whether the new scan
found the very next record, and if so what it will write. The
answer appears on an adjacent cell one or two ticks later.

Every positive launch on this seed has such a crossing. The same
test works with arbitrary changes **behind the first marker** in
the initial row for a selected launch. All observation is passive.

## How to recognize the crossing

A launch is a match of `1100000001000` at offset −26 from the
tick, after initialization. Follow the two high cells at its west
end one cell west per tick. Stop when either falls. Prefer the
eastern low if both fall. Call its position J and its side east
or west. One tick later the answer has been written at J−1.

Track that answer one site east per tick. Call this moving site B.
Keep the side of the first fall. Compare the incoming pair of each
later launch to B as follows.

| First fall | Test when the west cell reaches | Accept if |
|---|---|---|
| East | B+1 | The eastern cell is high |
| West | B+2 | Both cells are high |

Discard a pair if either member fell **before** that meeting.
Use the first accepted meeting. A later launch can already be
in flight when the first answer appears. The rule uses one
survival flag per scan. Arbitrarily many scans may overlap.

Why the different tests? A fall after t ticks indicates depth
2t−1 on the east or 2t on the west. A scan lasting strictly
longer always passes. If the two scans fall on the same relative
tick, only a change of side from east to west gives a deeper
record. For example depths 7 and 8 both take four ticks.

The first accepted scan therefore reads the first strictly deeper
record. A launch on rank k begins at S = 8192 × 2^k × (2n+1).
Every launch before S + 8192 × 2^k and after S is shallower.
The one at that reset is deeper. The meeting happens t ticks
after the reset. The detector needs neither k nor the period.

## What four cells tell us

Let R be the meeting tick. Take the following four cells from
two ticks ago, following the moving B. Use the same moving
offsets at each later time.

```text
offset       +1     0    −1    −2
at R−2        U     X     Y     Z
at R                            Z XOR (U AND [X = Y])
```

U is high exactly when the new marker is one cell deeper.
In that case the new scan writes X XOR Y on the ray at offset −1.
This happens at R+1 after an eastern first fall or R+2 after a
western one. Thus **Z changes if and only if the new marker is
adjacent and the new answer is zero**. With U low the new scan
can have farther to go. No answer at the adjacent slot is required.

At reset, the old first answer [returns to its ray](DepthCarry.md)
with a possible inversion and a delay of zero or one tick. The
decision U AND [X = Y] has the same value then as it does at R−2.
That equality follows from the local update in the blank gap. It
does not require X to stay constant throughout the gap.

## Scope and checks

* [Ordering](../../../Rule30/BobbinLogicDepthCarryEpoch.lean),
  [survival](../../../Rule30/BobbinLogicDepthCarryPass.lean) and
  [geometry](../../../Rule30/BobbinLogicDepthCarryMarker.lean)
  establish the first accepted meeting.
* [The decision](../../../Rule30/BobbinLogicDepthCarryFlag.lean)
  and [the physical window](../../../Rule30/BobbinLogicDepthCarryWindow.lean)
  give the two-tick action. [Prefix agreement](../../../Rule30/BobbinLogicDepthCarryObserve.lean)
  proves that the same detector works on all the permitted inputs.
* [The marker](../../../Rule30/BobbinLogicDepthCarryPredict.lean),
  [the enable](../../../Rule30/BobbinLogicDepthCarryEnable.lean) and
  [the new answer](../../../Rule30/BobbinLogicDepthCarryTell.lean)
  prove the prediction. [The final theorems](../../../Rule30/BobbinLogicDepthCarryLocal.lean)
  cover every positive launch on the original seed. For any rank
  and visit, four initial bits also realize all 16 input combinations
  at R−2. Each preparation repeats its combination 16 visits later.
* The [native replay](bobbin_logic_depth_crossing.py) with
  `--ranks 7` checked 112 preparations, including all four toggles
  per table. One extra run checked the header at every tick from
  32,768 through 73,728. The recording horizon belongs to the tests.

This is a relation between physical writes on one orbit. The
crossing test still needs concurrent observation and the 16 cases
use different starting rows. A program would have to control the
sequence of uses while retaining access to the rest of its data.
