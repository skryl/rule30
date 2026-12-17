# A nearest-neighbor circuit for the westward scan

The [westbound scan](../frost/README.md) runs under one
time-independent rule using only a site and its two neighbors.
The entire product alphabet is finite once the tag table is
fixed. The initial row differs from a single quiescent state
only at sites 0 through 2K, where K is the length of the
binary prefix through the last literal one.

**This theorem is about a larger cellular automaton.** Its binary
component is exactly Rule 30. The other components include the
startup chain, writer states, messages and alarm. The loader
also contains the input digits. The proof has not eliminated
this extra storage or shown the same alarm on the raw binary row.

## How a crossing fits in three sites

The flag moves west by one site per tick, examining two neighboring
raw bits on each step. The two writer registers for that step live
at those two sites. Each register moves east by one site per tick.
Suppose the flag is at x and first reads the raw bit at x. Its
second reading uses x−1 on the same row.

| Destination on the next tick | Computation | Old sites used |
| --- | --- | --- |
| x+1 | First writer's new state | x |
| x | Second writer's new state | x and x−1 |
| x−1 | Outgoing flag, pulse and accumulated alarm | x and x−1 |

The second and third destinations can independently evaluate the
two writer transitions in order. No site needs a cell two positions
away. On each tick the binary component uses the usual three-bit
Rule 30 neighborhood.

At the eastern edge a marker moves right from zero. It introduces
one message per tick using two short chains of startup stages.
The rightmost blank exterior supplies a constant high on a loader
line. Information from each stage crosses west to the next stage
as its own memory moves east. All input-dependent counters are
initialized by the finite prefix. No external actions occur once
the run starts.

## What reaches the alarm

Watch the accumulated alarm bit of the message at site zero at
every ordinary tick. Empty message slots give false. On the
[fixed five-rule table](../../penta/overview/README.md), an alarm occurs exactly if the
encoded two-counter machine halts, and on a halting input it occurs
again after any finite cutoff. The criterion requires no timing
or position calculation at the detector.

As a separate causal check, keep the auxiliary initialization
unchanged and clear every raw Rule 30 bit at startup. The alarm
then stays low everywhere forever. This shows a need for raw
contacts. It does not establish that the input is read exclusively
from binary data.

## Lean checks

* [Rule](../../../Rule30/TrackChimeFrostGridRule.lean) defines the finite
  tile, radius-one update and finite seed. `Grid.projection`
  holds for every initial state, including malformed circuits.
  `Grid.tails` and `Grid.quiescent` check the fixed exterior.
* [Start](../../../Rule30/TrackChimeFrostGridStart.lean) proves both
  startup streams and the message at the advancing boundary.
* [Pass](../../../Rule30/TrackChimeFrostGridPass.lean) verifies both
  directions of motion and every crossing.
* [Result](../../../Rule30/TrackChimeFrostGridResult.lean) proves
  `Grid.fixed`, `Grid.universal`, `Grid.skipped` and the muted
  experiment `Grid.contrast`.
