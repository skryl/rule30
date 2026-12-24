# Two independent probes with one local meeting

One data probe and one clock probe start together. Each turns on a
**different physical first-low scan**. Neither receives messages from
the other during flight. Both return modes emit a pulse at each stride
endpoint. The first and only co-located pair of return pulses starts
the next transition.

This removes the shared long-distance control of
[Tandem](TWIN_GATED_BUNDLE_CHAIN_TANDEM.md), the absolute reference
line of [Spine](TWIN_GATED_BUNDLE_CHAIN_SPINE.md) and the prelaunched
bank of [Junction](TWIN_GATED_BUNDLE_CHAIN_JUNCTION.md). The paths
and their interaction are still **external**. They neither write cells
nor run as signals generated inside Rule 30. The result establishes
exact termination for this observer model, leaving Rule 30
universality open.

## Two different turns

Use the same accelerated encoding and periodic table as Spine. A
visit with argument i has physical front d i, rear zero and frame
gain E = 5 G − 1. Write

```text
B(r,z) = (123360 G r + 15 z, 181116 G r).
```

These are ticks and rays. The actual site is tick + 408 − ray.
The formulas below give relative displacements.

* Data samples the origin and strides by B(1,E+d) until the first low.
  It reads the stop wire, reporting halt on a low. Otherwise bounded
  serial scans give the multiplier a, adjustment z and payment w.
  Put c = w+d−z. For an active instruction c is positive and
  a i + c = d n where n is the true next argument.
* Clock samples the origin and strides by B(2d,2d E+d) until the
  first low. Its next action is independent of every command field.

Each probe takes i outward strides before the low. The clock requires
no knowledge of the data turn, nor does the data probe wait to learn
when the clock turns. The respective endpoints are typically at
different times and positions.

## The local meeting

From its low the clock begins emitting return pulses immediately,
then after every stride B(1,E−1). Data emits its first return pulse
at B(c,(E−1)c) relative to its own low. This interval includes the
serial command reads. For each further pulse it takes the stride
B(S,E S−a) with S = 2d−1+a.

A return pulse at B(r,v) has the following coordinates.

| Probe | Frame r | Offset v |
| --- | --- | --- |
| Data after t return strides | i+c+S t | E r+d i−c−a t |
| Clock after m return strides | 2d i+m | E r+d i−m |

Both coordinates must match. Thus m = c+a t and (2d−1)t =
(2d−1)i. The meeting is unique at t = i and m = d n. Its frame is
d(2i+n), a full number of program periods. Its front is d n, and
`Escort.returned` proves the entire translated later row supports
the next launch with the same periodic stock.

## What the probes supply

`Trail` and `Ray` describe a single fixed stride repeated until a low
and a single stride repeated in return mode. `Data` and `Clock` are
defined separately. Only the data probe uses the three finite fields.
`paired`, `collision` and `position` certify the simultaneous event
at the same physical cell and tick. `history`, `continuation` and
`unique` prove the invariant over every reachable visit.

The observer selects which events matter. In particular,
`Escort.candidates` proves that every d-th clock return pulse alone
supports a valid whole-row view for the corresponding candidate.
Only the external meeting singles out the true successor. A halt
wire at an arbitrary candidate is insufficient.

`Escort.correct` proves termination equivalence for the fixed
719-label universal interpreter under this pair of external paths.
Each stride stays inside the light cone and the only interaction
requires co-location. The lengths of the flights and the separation
of the probes have no fixed bound.

## Verification

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort
```

The two Python generators have no coordinates or access to each
other. A scheduler applies their strides in time order. An independent
planner computes queries and expected contacts from the source table.
Small AVX-512 cases check separated physical low events and a
transition to a later stop. The full interpreter is a Lean result.
