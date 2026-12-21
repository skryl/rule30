# A zero alarm that leaves an unbounded countdown running

The input to this circuit is a [computed period-29 count](CARRIER29_SELECT.md)
`k`. One fixed local detector fires exactly when `k = 0`. The probe
does not consume the count. For `k = 16r` the same orbit also runs
**r arithmetic rounds and a terminal program** on three actual cells.
The zero test takes place eight ticks into the first round or terminal
program. Later detector reporting is independent of the register reads.

## Three cells and a delay

The [116-tick stage](CARRIER29_RIM_QUARTER.md) sends a marker after
`L = floor((ceil(k/2)+d)/2)` periods. The low digit `e` is
`(ceil(k/2)+d) mod 2`. Its receiving register occupies eleven rays.
Ray j is at site `t−n−j` at time t, before a single translation to
align the detector. The flag h is on ray 8. The low and high bits
of P are on rays 9 and 10.

For `L = 4r`, the loop acts on the current values every 464 ticks.
P is always interpreted modulo four.

| Old h | New P | New h |
| --- | --- | --- |
| 0 | P + 1 | 1 |
| 1 | P − 1 | 0 |

At any earlier round, flipping just h changes the next P by two.
The remaining number of rounds and the eventual branch stay the same.
The waiting loop alternates between two states. The unbounded part
of this machine is the remaining delay.

The arriving marker selects the final arithmetic. All three paths
finish 44 ticks after arrival. The inputs in this table are the flag
and pair left by the loop.

| Branch | Condition | New P | New h |
| --- | --- | --- | --- |
| A | e = 0 and k even | P + 3 + 2h | 1 − h |
| B | e = 0 and k odd | 1 − P + 2h | 1 − h |
| C | e = 1 | P + 2 + 2h | 1 − h |

For example, with switch d = 0, counts 15, 16, 17 each perform one
loop round and then select B, A, C respectively. All cells are
evolved by ordinary Rule 30. Marker classification in the replay
labels the resulting trace.

## An update can disappear and then reappear

Here is a more detailed view of C. Each row takes h and P from the
preceding checkpoint. Times are measured from the marker.

| End tick | New P | New h |
| ---: | --- | --- |
| 8 | 2 − P | 1 − h |
| 12 | 3 − P + 2h | h |
| 21 | P + h | 1 − h |
| 24 | P + 1 + h | h |
| 34 | P − 1 | h |
| 40 | P + 2h | 1 − h |
| 44 | P + 2h | h |

Change only the generated flag at age 12. The next pair differs at
21, agrees at 24, differs by two at 40, then agrees again at 44.
The controller really reuses its state. The arithmetic suffix laws
also hold after changing the pair itself at any checkpoint.

## Fixed stationary alarm

For the zero detector set `d = 1` and initialize `(h,P) = (1,1)`.
At age eight from the start, ray 10 is zero exactly when `k = 0`.
During all eight preceding ticks the pair emits the same western
trits `12201212` in every case. The receiver is prepared against
that common sequence. The input count and the earlier computation's
answers are never needed in that preparation.

The resulting board has an alternating western tail and a period-35
eastern tail. The [stationary detector](DOCK.md) looks for a fixed
193-site word starting at site −194. It reports once on zero and
is silent forever on positive counts. At a diagnostic intervention,
inverting the high bit of P at the handoff reverses this decision.
That same physical change remains visible on the high ray at every
later tick. The natural run contains no interventions.

The detector reports a zero test at one installed checkpoint.
Register samples move with the rays. A [199-ray receiver](CARRIER29_RIM_DUET_BRIDGE.md)
can now route this computed decision into a new count on the same
orbit. Indefinite reuse with unbounded working storage and an intrinsic
halt signal remains open.

## Replays

```sh
python -m research.general.lamp_stop.carrier29_rim_duet 1011 --repeat
python -m research.general.lamp_stop.carrier29_rim_duet 0 --edit 12 8
python -m research.general.lamp_stop.carrier29_rim_duet 0 --repeat --alarm
python -m research.general.lamp_stop.carrier29_rim_duet 1 --repeat --alarm
python -m research.general.lamp_stop.carrier29_rim_duet 1 --repeat --alarm --edit 8 10
RULE30_DUET_DOCK=1 python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet
```

`--repeat` takes sixteen copies of the word. The first example makes
three complete updates. `--edit T J` applies a diagnostic inversion at
ray J, T ticks after the register starts. Build `hidden_tile_pin` and
`orbit_fast` for the optional large detector replay. The one-bit
repeated examples use the same western preparation and check the
expected reporting tick 1,129,082 and its neighbors. The formal
result covers every tick.

## Kernel-checked statements

* [Cycle](../../../Rule30/LampStopCarrier29RimQuarterDuetCycle.lean) and
  [Cue](../../../Rule30/LampStopCarrier29RimQuarterDuetCue.lean) preserve
  the remaining delay through any earlier read or edit.
* [Checks](../../../Rule30/LampStopCarrier29RimQuarterDuetChecks.lean),
  [Edit](../../../Rule30/LampStopCarrier29RimQuarterDuetEdit.lean) and
  [Cause](../../../Rule30/LampStopCarrier29RimQuarterDuetCause.lean)
  verify the branch tables and later causal effects.
* [Board](../../../Rule30/LampStopCarrier29RimQuarterDuetBoard.lean)
  loads either flag and all four pair values on fixed exteriors.
* [Face](../../../Rule30/LampStopCarrier29RimQuarterDuetFace.lean),
  [Wire](../../../Rule30/LampStopCarrier29RimQuarterDuetWire.lean) and
  [Dock](../../../Rule30/LampStopCarrier29RimQuarterDuetDock.lean)
  establish the common history and connect the detector.
* [Zero](../../../Rule30/LampStopCarrier29RimQuarterDuetZero.lean)
  proves exact zero and continuing arithmetic jointly, including
  independence of the western patch for equal-length source edits.
  [Single](../../../Rule30/LampStopCarrier29RimQuarterDuetSingle.lean)
  follows the contact edit through the detector and all later high bits.
