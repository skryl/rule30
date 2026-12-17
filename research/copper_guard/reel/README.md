# Two generated symbols and a cancel pulse

[Reed](../reed/README.md) can now read two generated symbols at
one stationary receiver on a single orbit. On two misses the receiver
generates a third pulse that closes the listener without reporting.
The result holds for every size of the four [Fuse](../../copper/fuse/README.md)
inputs. [The main theorem](../../../Rule30/CopperGuardReelResult.lean)
equates an accepted report with eventual exhaustion of the source.

The listener reads only site 2 at each ordinary tick. It has seven
states and receives no dates, sizes, gap information or program data.
The installation still targets one particular command, as in
[Dart](../../copper/dart/README.md). A source with an unknown number of future
visits remains open.

## What the station sees

The [complete moving parse](../../../Rule30/CopperGuardReelRead.lean) at
command K = 92 + 14n starts with the generated bits a and b. Their
physical values are a at rank K + 1 and the complement of b at
rank K + 2. Both ranks are genuine on every branch. Their spacing
can depend on a.

For each n all four inputs use a common program header, command
date, first tap site, station and report calendar. The strobe stride
can depend on b. Initial cells can vary at or west of the first tap's
initial position. All rows use the same periodic western background
and a zero eastern background.

Let V be the first Reed test time. The Wicket sample at the same
site eight ticks later is b. If b is high, the station reopens.
Its next sample is a. Two highs cause a third low automatically.
The [three samples](../../../Rule30/CopperGuardReelSender.lean) arrive
[before the next source command](../../../Rule30/CopperGuardReelTime.lean).
Accepted reports reach site 2 after the actual first empty state.

| a | b | Wicket samples through first low | First 00 completes at site 2 | Listener |
|---|---|---|---|---|
| 0 | 0 | 0 | D | accept |
| 0 | 1 | 1, 0 | D + 11 | accept |
| 1 | 0 | 0 | D | accept |
| 1 | 1 | 1, 1, 0 | D + 22 | close silently |

The [listener](../../../Rule30/CopperGuardReelListener.lean) stores the previous
bit and the next tick modulo three. A seventh state is permanently
closed. On the first 00 it closes, emitting a report exactly when the
completion tick has residue 0 or 1. D always has residue 1. The
double miss therefore closes at residue 2 and no later noise can
produce a false report. The 11 branch does produce a physical wave.

## How unequal gaps reach the same plate

With gap g, the first h = floor((g − 1)/2) ticks close the blank
corridor to one or two cells. At the turn there is a three-cell
word ending at the westbound head. Its first two cells have OR
equal to the complement of b. If they are both low, the last
contains a. [This meaning survives](../../../Rule30/CopperGuardReelCoast.lean)
any further westward flight through zero cells.

The [installer](../../../Rule30/CopperGuardReelSocket.lean) fits that blank
corridor and the western gate by taking preimages before the run.
The common travel time M is twice the dyadic rank period. The
bound g ≤ 2M leaves M − h ticks of westward travel. There are
no edits on the normal orbit.

With A the Reed input site, the final three cells arrive at
A + 12 through A + 14. The same 25-bit stock, 33458732 packed
low site first, occupies A − 13 through A + 11. Thirteen ticks later
the OR appears at A. On a miss, ten guaranteed bits starting at A
encode a. [The second test](../../../Rule30/CopperGuardReelStopFlow.lean)
receives the complement of a eleven ticks later. A second miss leaves
one of just two guaranteed eight-bit words, 102 or 166. Both force
[the cancel](../../../Rule30/CopperGuardReelStopCancel.lean) eleven ticks later
for every eastern continuation.

A shorter [nine-tick plate](../../../Rule30/CopperGuardReelCoast.lean) also
accepts either spacing. After two misses it leaves a further test open.
The thirteen-tick version supplies the cancellation needed for an
all-time decision.

## Counterfactual checks

On a separate diagnostic copy, [replace only the two symbols at
the turn](../../../Rule30/CopperGuardReelTurn.lean). The gate and all other
cells stay fixed. All sixteen combinations of original and replacement
inputs yield the replacement verdict. [The proof](../../../Rule30/CopperGuardReelDiagnostic.lean)
covers the entire observed column, including the original history
before replacement. The altered movie carries no claim about continued
execution of the original source.

## Replay

```sh
lake build Rule30.CopperGuardReelTime Rule30.CopperGuardReelDiagnostic
python3 -m unittest discover -s tests -p test_copper_guard_reel.py
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/reel-bank
python3 -m research copper_guard_reel --rank 17 --native /tmp/reel-bank
python3 -m research copper_guard_reel --rank 22 --native /tmp/reel-bank
```

The numerical examples use small ranks, shortened travel and a closer
station preserving the phase and residue. At rank 17 the gaps are 3 and
6. The first 00 completes at tick 1645, 1656, 1645 or 1667 in table
order. At rank 22 both gaps are one, and those times are 1513, 1524,
1513 and 1535. Only the first three inputs report in each case.
The full source schedules and perpetual silence of the listener on 11
are Lean results.
