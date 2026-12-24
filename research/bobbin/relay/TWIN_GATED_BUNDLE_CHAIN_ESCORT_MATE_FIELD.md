# What the two independent probes actually read

The [coincidence reader](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md) gives
the same answer on a much simpler medium. One fixed periodic pattern
slides east. One straight boundary moves west. The two move independently.

**Every visit has exactly the same date and site.** Both probes also
take the same paths in the same modes and receive the same observations
between visits. This holds for every encoded two-counter program and
input, for arbitrarily many transitions. The controller, start point,
directions and coincidence test are unchanged. Only the field behind
the probes differs.

The termination theorem for Rule 30 still holds. This comparison shows
why the theorem leaves universality open. The probes and their meeting
rule can implement the reduction using only two rigid motions in the
observed field. They do more than recognize a pattern indicating halt.
A useful next test is to replace their meeting rule by a feature that
Rule 30 itself produces at the right visits.

On actual Rule 30 rows, [a nonhalting input copies the terminal
neighborhood](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md) for any fixed
radius and observation duration. This is a separate result about
local recognition at the pin.

## The comparison field

The alphabet has two components. At each tick the first component copies
its western neighbor. The second represents a half-line. Only its edge
cell has a phase, which tells it when to step west. Neither update
depends on the other component. Both are radius-one rules.

Write W = 543348, A = 370290 and j = 408 + t − x for physical site x
at tick t. Write j = Wr + k for the sampled rays. The paint on a ray
depends only on k and on bit r of the original repeating program.

| Offset k | Visible bit |
| ---: | --- |
| 45410 | Program bit |
| 46413 | High inside the half-line, otherwise the complement of the program bit |
| 46414 | High inside the half-line, otherwise the program bit |
| Other | Low |

For the fixed interpreter d = 4326, the paint has spatial period
5913400135746391142400000 on the left. The east exterior is blank.
Only the location and phase of the edge vary with the input. Given
the initial load a, the first position outside the half-line is

```text
408 + ceil((W(15a + 31665) − A·46414 − (W − A)t) / A).
```

The formula describes the motion. A finite phase at the edge implements
it one tick at a time. All cells other than this edge have constant
second-component values until the edge passes.

## Why no observation can tell them apart

At frame r and delay b, the reference point in tick and ray coordinates
is (370080r + 15b, Wr). The covered region has b ≤ 14r + a. Within
this region the Rule 30 pin reads the same program bit as the sliding
pattern. The two guard cells agree with the two shaded offsets. They
both read high until equality, when one falls. The estimate includes
both cells despite their one-site separation.

The gap to the boundary at launch is a whole number of scan strides.
Each scan that reads two highs consumes one stride. After reaching
the boundary, all further measurements stay on the covered side.
The blind return pulses consult no cells. At their sole meeting the
new gap is again a whole number of strides. In particular, **the
comparison boundary is never moved to a new origin**. Induction on
probe steps and on launches now gives equality of both traces, with
no extra visits on either field.

This concerns the cells inspected by this reader. No equivalence of
the entire Rule 30 diagram to the comparison field is asserted.

## Verification

The Lean namespace is `Escort.Mate.Field`.

* [Periodic paint and edge](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateField.lean),
  [guard pairs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldGuard.lean)
* [All sensor steps](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldStep.lean),
  [meetings](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldMeeting.lean),
  [visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldVisit.lean)
* [Local evolution and fixed exteriors](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldShift.lean),
  [one observer for both fields](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldObserver.lean)
* [Equal visits, traces and termination](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExact.lean)

The reduced test evaluates the comparison formulas at all sample
points from the eleven-frame native Rule 30 fixture. Both tables
reach the high pin at tick 3702780. The test also checks large
coordinates and both sides of the boundary.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExact
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_escort_mate_field
```
