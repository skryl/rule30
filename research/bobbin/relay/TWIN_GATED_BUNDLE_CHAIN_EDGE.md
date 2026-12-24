# One moving boundary gives every scheduled answer

Take the [fixed two-probe reader](TWIN_GATED_BUNDLE_CHAIN_PROBES.md).
Leave its starting point, paths, contact rules, program table and halt
test unchanged. Replace the entire Rule 30 space-time field by rows
of this form.

```
                            endpoint
                              ↓
west  … 1 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 …  east
```

Each tick the endpoint either stays or moves west one site. Those moves
repeat periodically. The input determines only a translation and a
starting phase. This synthetic wall has no working registers.

**The probes visit exactly the same instruction positions and report
the same halting answers.** The equivalence holds for every CM2
program and input, for arbitrarily many instructions. The reader and
its unbounded distances can account for the computation. This closes
one proposed route from the scheduled alarm to universality. It does
not rule out Rule 30 universality or other observation procedures.

## Why the probes cannot tell

Let P = d+1, K = 14850+1140d and W = 21796+1687d. The datum is i.
Use a ray coordinate w = t+408−x at ordinary tick t and site x.
The probes only ask about two kinds of points.

| Sample | t | w | The threshold bit is high when |
|---|---|---|---|
| Gate | Ks+15k | Ws | Pk < Pi+s |
| Follow-up | Ks+15k+780 | Ws+1120 | Pk < Pi+s+1 |

These inequalities concern the **synthetic field**. The theorem on
the Rule 30 side matches the gates through the first low and the
subsequent scan through its first high. It makes no assertion about
later unused samples.

On the initial gate path put s = k = r. The first low is exactly
r = i+ceil(i/d). Next hold k = r and advance s = r+z. The follow-up
becomes high at the first z with Pr < Pi+r+z+1. This z is (−i) mod d.

The next origin has a whole number n of P-record periods and a delay
of k pulses. From there both inequalities hold with input i+n−k.
The probes use their separation to make this count the output of
the chosen arithmetic instruction. The same shift calculation works
for every return, including the identity trips used to fetch digits.

* [Read](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRead.lean) matches both initial scans.
  [Rebase](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRebase.lean) handles the translated origins.
* [Walk](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeWalk.lean) defines one reader with no access
  to the initial number. [Result](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeResult.lean) proves
  that all visits, completed reports and alarm tests agree on a first
  comparison field. This intermediate field permits one extra lit cell.
* [Lanes](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeLanes.lean) shows why the rest of each
  row can be changed. The probes use only the two ray classes in the
  table, even after a return. [Boundary](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeBoundary.lean)
  proves that a **solid half-line** suffices. `universalReader` is the
  combined theorem.

## How a solid boundary can do this

In the moving ray coordinates the endpoint advances by either one
or two units per tick. This corresponds to waiting or moving one site
west in ordinary coordinates. For a fixed divisor the motion repeats
after T = KP+15 ticks, by which time the endpoint moved WP−T sites
west. Changing i by j shifts the pattern 15j ticks later and 15j sites
east. None of the probes affects it.

For exact integer arithmetic put C = P(t−15i). Write C = qT+r with
0 ≤ r < T, using floor division even when C is negative. Define

```
A = 340P−15
B = PW−T−A
F(r) = r + min(r,A) + min(max(0,r−780P−15),B)
endpoint(t) = t+407 − qW − floor(F(r)/P)
```

The three interpolation values are F(0) = 0, F(780P+15) = 1120P
and F(T) = WP. The first and middle values place the transitions on
the required sample rays. The last joins adjacent periods. The
[slope bounds](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRamp.lean) and
[period calculation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeMove.lean) prove the
[unit-speed motion](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeWall.lean) for all inputs.

## Independent checks

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeBoundary
make orbit_fast
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_edge
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_edge 2 2
```

The [comparison](bobbin_relay_rail_twin_gated_bundle_chain_edge.py)
uses the existing external reader to obtain its requests from the
moving wall. It checks them on the native Rule 30 runner and replays
the same reader from the resulting bits. For the small two-entry
table with initial value 2, all 20 requested bits matched. The two
instructions ended at tick 873885, site −409377. The tests also
check every tick of one period for d = 1, 2 and 3 and compare
selected phases for the fixed d = 4320. These are finite checks.
The all-input result is the Lean argument.
