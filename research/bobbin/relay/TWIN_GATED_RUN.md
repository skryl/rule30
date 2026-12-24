# Signed arithmetic and the first underflow

The [two NANDs and two speed records](TWIN_GATED.md) run on one
Rule 30 orbit. Lean now proves every legal visit, the intermediate
markers, the full count returned to the next instruction and the first
underflow signal. The proofs include arbitrarily late signals and
a family that never signals.

## What selects a subtraction

The register consists of a pulse count `i` and an independent bit `b`.
The first operand `c` produces `u = NAND(b,c)`. The second operand
`d` produces `v = NAND(u,d)`. The next register is `(i+u−v,v)` if the
subtraction fits. Command 10 leaves the count alone at marker 0 and
subtracts one at marker 1. Either way it sets the marker to 1. Command
11 retains the marker and uses it to add or subtract one.

At the start of instruction `j`, set `t = 4+1365j` and `n = 22+1958j`.
Ray `r` means site `tick−r`. The following reads are consequences of
ordinary evolution.

| Cut | Tick | Ray | Pulse count | Marker |
| --- | ---: | ---: | --- | --- |
| Incoming | t | n | i | b |
| First NAND | t+180 | n+266 | i | u |
| Second NAND | t+855 | n+1245 | i+u | v |
| Before debit | t+1350 | n+1958 | i+u+1−v | v |
| Next legal visit | t+1365 | n+1958 | i+u−v | v |

On a cut with count `m` and ray `r`, samples of ray `r−1` at
15-tick intervals are high exactly `m` times before the first low.
Five ticks after that low, ray `r−2` holds the marker. The next
operation receives the whole train regardless of whether it is read.

The simpler underflow test reads one cell per visit, at tick
`1354+1365j`, site `−625−593j`. The first low occurs precisely when
`i=0`, `b=1` and `c=1` first hold together. All samples stay high
if and only if every command is legal.

## A recurring choice after arbitrarily many increments

Start with the low marker and give the machine `k` copies of 01, then
one of the following two records. Both have a tail of 11 forever.

| Record | Consequence |
| --- | --- |
| 00 | The count stays at k and the marker rises. Each 11 takes one unit until the first low at instruction `2k+1`. |
| 01 | The count becomes k+1 and the marker remains low. The count at visit j is j, and no low ever occurs. |

The only initial differences are sites `−1157−1958k` and
`−1158−1958k`. The western background has period 1,958 and the same
absolute phase for every k and both choices. The eastern background
is blank. [Replay the k = 3 case](TWIN_GATED.md#signed-arithmetic-replay).

## Proof map and limits

All modules have prefix
[`Rule30.BobbinRelayRailTwinStageTurnGated`](../../../Rule30/BobbinRelayRailTwinStageTurnGated.lean).

* [Action](../../../Rule30/BobbinRelayRailTwinStageTurnGatedAction.lean)
  and [Read](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRead.lean)
  give the two NANDs, opposite speed changes and the raw reads.
* [Stream](../../../Rule30/BobbinRelayRailTwinStageTurnGatedStream.lean)
  and [Start](../../../Rule30/BobbinRelayRailTwinStageTurnGatedStart.lean)
  prove the unbounded sequence, initial layout and exact first-low test.
* [Literal](../../../Rule30/BobbinRelayRailTwinStageTurnGatedLiteral.lean)
  identifies the two adjacent positive copies of each operand.
  [Family](../../../Rule30/BobbinRelayRailTwinStageTurnGatedFamily.lean)
  and [Common](../../../Rule30/BobbinRelayRailTwinStageTurnGatedCommon.lean)
  prove both long-run outcomes and their common background.

The command positions are fixed. The marker controls signed arithmetic
and the count determines underflow. There is no demonstrated route
from the zero test back to an arbitrary next command preserving the
whole count. No claim is made about subsequent instructions after the
first low. The detector uses a moving schedule. An independent second
unbounded store and a general halt mechanism remain open.

A [two-ended input](TWIN_GATED_REAR.md) can supply the marker from
a second count’s zero status once. The front result survives. The next
step is to keep the rear count available as well.
