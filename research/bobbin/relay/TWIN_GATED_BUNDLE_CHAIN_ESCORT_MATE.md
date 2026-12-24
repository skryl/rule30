# Two independent readers meeting at a halt pin

Two read-only probes start together at **site −45002 on tick zero**.
A high there means halt. On low they leave and start two separate
journeys. Each probes its own guard and receives its own instruction
from a Rule 30 program. On returning, each emits a sequence of pulses
at fixed intervals. **Exactly one pulse from each sequence occurs
at the same site and tick.** That coincidence is the next visit.
Both stop emitting and jointly read one raw bit there. High ends the
run, low starts another pair of journeys.

[Mate.detector](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFixed.lean)
proves that the observer reports a high at a visit exactly for the
terminating two-counter programs and inputs. Unlike
[Prism](TWIN_GATED_BUNDLE_CHAIN_ESCORT_PRISM.md), the probes have no
shared state or communication while apart. They need no global date,
position, distance test, fixed reference line or bound on visits.

**The probes are external.** Their coincidence is an interaction
between the probes themselves. Rule 30 supplies the cells they sample
and evolves without intervention. The proof gives no local Rule 30
pattern identifying genuine visits without the probes. It does not
establish intrinsic universality.

A [passive comparison field](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_FIELD.md)
now reproduces all observations, paths and visits with the very same
probes. Its periodic stripe and moving boundary evolve independently.

[The full neighborhood of a halt pin](TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
can reappear in a nonhalting Rule 30 run, however large a fixed
neighborhood is chosen. Distinguishing genuine visits is essential.

## What a probe does

Write a displacement as a pair (ticks, rays), with physical shift
equal to ticks minus rays. From an origin at physical site 408 the pin
lies at (0, 45410), the guard at (31665, 46413). Put

```text
W(r,a) = (370290 r + 15 a, 543348 r).
```

Here r counts frames. Parameter a shifts time relative to a constant
front count. The formulas describe the geometry. Neither number is
kept by a probe. For program dimension d the following are constants.

```text
t = 50000 d (d+1)      T = 64 t         P = 42 T
C = P d                B = P (d+1)     G = 64 · 42 (d+1)
```

A visit at logical value j has front B j. The program starts at frame
P j modulo C. At the absolute start the first value is a multiple of
d, so the same western pattern serves every input. The two probes use
different constants throughout the journey.

| Probe | F | e | b |
|---|---:|---:|---:|
| First | 0 | 1 | 20 + h |
| Second | C | d + 1 | 40 + h |

After a low visit each probe goes to the guard. Its four-bit mode
has the following 16 possibilities.

1. **Scan.** While the guard pair is 11, move by W(F,B). After
   exactly j strides the first split occurs. Relative to the
   translated origin the contact is at W(F j,B j) plus the guard.
2. **One of five header positions.** Look at the pin over frames
   h = 2, 3, 6, 12, 18 in order, relative to this contact frame.
   The first high selects the current h. Write E = T e and
   v = G − 64 e h.
3. **One of five wait directions.** Inspect the pin at
   W((E+v)m + b, −G m) relative to that same contact frame,
   for m = 1, 2, … . Only the first stride needs an adjustment,
   after which the stride is constant. Stop at the first high.
   Its index w is never stored. For the correct next value n
   the compiled instruction satisfies h n = 42 j + w.
4. **One of five return directions.** Emit the first pulse at a
   displacement W(v − b, −G) from the high. Emit again every
   W(v, −G). No raw bits are inspected on this leg until a
   simultaneous arrival of both probes.

[Table](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateProbe.lean) ·
[Forward motion](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateLocal.lean) ·
[Bounded modes and steps](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFinite.lean)

## Why they meet exactly once

Return pulse k ≥ 1 lies at the pin over

```text
W(F j + E w + v (w+k), B j − G (w+k)).
```

Equality of ray coordinates fixes the first argument of W. Equality
of tick coordinates then gives equal k on both sides. The difference
of the two frame counts is zero exactly when

```text
64 d h (w+k) = C j + T d w
     h (w+k) = t (42 j + w) = h t n.
```

Thus k = t n − w, strictly positive by the instruction bounds. At
this unique common pulse the displacement is W(B n − P j, B(j−n)).
The translated row again has an admissible front B n. Since
B n = P n + C n, the western program is at phase P n modulo C.
There is no reload between visits. The proof transports the path
back to absolute coordinates on the original spacetime.

[Pulse trains](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMatePulse.lean) ·
[Absolute collision](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateTouch.lean) ·
[Restored port](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateRestore.lean) ·
[Arbitrary visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateOrbit.lean)

## Verification

The fixed [Launch](TWIN_GATED_BUNDLE_CHAIN_ESCORT_LAUNCH.md) source
uses d = 4326. The western spatial period in this construction is
5913400135746391142400000, the eastern background is blank. Even one
outward stride of the second probe takes 4030127391233111616000000 ticks.

* The Lean proof covers the full dimensions and arbitrary visits.
* The arithmetic tests skip the interiors of long runs on synthetic
  data. They include a five-label program exercising all directions
  and 160 large input cases.
* The AVX-512 replay uses a reduced one-lane example on one physical
  orbit, with front 4 and eleven real stock frames. Both guards see
  11 followed by 01 in increasing site order. Both header and wait
  reads are high. At the first return pulses on frames 7 and 8
  the pin is high in both places, but those pulses arrive apart.
  The second pair of pulses meets at the same high on frame 10,
  tick 3702780. The extra samples at the first pulses are diagnostic.
  This reduced test does not execute the compiled interpreter.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_mate.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate
```
