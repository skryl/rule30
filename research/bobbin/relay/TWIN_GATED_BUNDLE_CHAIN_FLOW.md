# Division by a periodic clock and a moving zero test

Choose a positive divisor `d` once. The same western period,
blank east and observation rule work for **every natural input** `i`.
The finite data patch depends only on `i`. There is no parameter for
the number of steps or the input bound.

A detector samples one cell per stage until the first low. From that
cell go 780 ticks forward and 340 sites west. This second physical bit
is high exactly when `d` divides `i`. Reading the full remainder takes
at most `d` samples after the trigger.

The quotient is a count of elapsed clock periods. A reader reporting it
numerically needs an unbounded counter. A reader deciding divisibility
only tracks the fixed cadence and the delayed bit. Both are passive.
[Repeated division](TWIN_GATED_BUNDLE_CHAIN_DIGITS.md) uses the report
to locate the next dividend on the same orbit.

## One clock tick

The [forward transition](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowStep.lean)
uses a record with preset `D`. Over a whole record the register update is

| Rear at entrance | New front | New rear |
|---|---:|---:|
| Zero | A+1 | D |
| Positive | A | B−1 |

Here A is the incoming front and B the incoming rear. A step takes
`14850+1140D` ticks and moves the port `6946+547D` sites west.
The same moving-frame prefix format is restored. All remaining
records are preserved, even on an infinite continuation.

The [general invariant](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRun.lean)
allows a different preset at every step. Its initial record at each
stage includes the sign of the corresponding rear. The rear depends
on the presets and initial rear alone. An arbitrary such stream need
not be a legal periodic background.

For division, start with A = i and B = 0. Repeat `D = d`. The rear
visits `0,d,d−1,…,1` forever. Each record is `21796+1687d` cells
wide. The common west is exactly the repetition of a zero record
and d positive records, read outwards from site 407. The east is
blank after site `12186+2932 max(0,i−500)`. The
[compiler](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowShared.lean)
puts the finite input between these boundaries. Its `literal` theorem
shows why the executable can omit the inverse alignment phases.

## The first low

At stage r the front contains i plus the number of rear zero visits
strictly before r. Comparing this to r consumes one unit of the
difference per positive rear visit. The first equality produces
a low on the path

```
t = (14865 + 1140d) r
x = 408 − (6931 + 547d) r
```

This happens at `r = i + ceil(i/d)`, including r = 0 for zero input.
The [arithmetic](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowHit.lean)
also proves that at this instant the rear is `(−i) mod d` in the range
from 0 through d−1. The reader can find the event without knowing i.

From this first low, the z-th follow-up cell is

```
tick = t + 780 + (14850 + 1140d) z
site = x − 340 − (6946 + 547d) z
```

The [first high](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowResidue.lean)
is at z = 0 for a multiple, otherwise at `z = d − (i mod d)`. Until then
the rear is counting down and the unshifted front does not change.
The first rear zero increments it. The
[division theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision.lean)
proves existence and uniqueness of the report, including
`floor(r/(d+1)) = floor(i/d)`.

This gives a different output interface from the
[finite divider](TWIN_GATED_BUNDLE_CHAIN_DIVIDE.md). That divider
retains two values in physical registers at a prescribed depth.
Here the quotient is in the timing of the event. At a later port
it can be read directly as a unary register and divided again.

## Checks

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow 3 4
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_flow
```

[Direct replay](bobbin_relay_rail_twin_gated_bundle_chain_flow.py)
uses ordinary forward Rule 30 on exact light cones. For divisor three
and inputs three and four, the two rows each have 11,779 data cells
and the same 107,428-cell period. The first follow-up bit is high at
tick 73,920, site −34,220 for three. It is low at tick 110,490, site
−51,364 for four, followed by a first high at z = 2. The tests also
compare Python and native sampling and run a mixed preset sequence
through the return to a periodic tail.
