# A physical residue table with an unbounded successor event

The periodic west row now carries every instruction of a residue machine.
One observer works for **all** tables of the same dimension and slot width.
It has no access to the lookup function or to the current integer. Its
final scan stops at the entire successor, including the branch's additive
constant. This is a moving-probe result. The probes are external and their
separations can be unbounded.

## Packing the program

Write the dividend as `i = d q + r`. A row of the table is either a stop
or a pair `(a,b)` with successor `a q + b`. Use `(d,r)` for the passive
continuation at a stop. Give residue `r` two successive slots in a
repeating period of `2d` slots.

| Slot | Punch |
|---|---|
| `2r` | 0 at stop, otherwise `a+1` |
| `2r+1` | `d(b+1)−r−1` |

Choose a common positive width `G` exceeding every punch. Each slot has
`2G` records from the [tag return bank](TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN.md).
Its midpoint pays the punch plus one into the front. Its end has earned
exactly `G` and cleared the rear. Initialize the front to `(2G+1)i` and
the rear to zero. For fixed `G` and input, all tables have the same finite
data patch.

## Three scans of raw cells

In time and leftward light-ray coordinates use
`B(u,z) = (30840 G u + 15 z, 45279 G u)`. The site at `(t,w)` is
`408+t−w`. Put `H = (15990 G,23483 G)`.

1. Read `B(2k,(4G+1)k)` until the first low. This occurs at `k=i`.
   A finite phase tracks `k mod d`.
2. From there add `H`, then advance in steps of `(15,0)` to the first
   low at index `j`. The single sample at `j=1` is low exactly at a
   stop. Otherwise `a=j−2`. Every `j` is at most `G`.
3. Put `P=2d+2`, `L=GP+2G+1−a` and `δ=G+d−r+ar`.
   A marker from `H+B(1,δ)` advances by `B(P,L)`. The observed opcode
   selects this marker from a finite bank already in flight. At its
   low, hop by `B(1,δ−j)`, then chase with stride `B(2d,2dG−a)`.
   They meet uniquely at `H+B(Pi+1,Li+δ)`. From there follow one ray
   in steps of `(15d,0)` to its first low.

The last slot has residue index `2r+1`. Its terminal pulse satisfies

```
(2G+1)i + G(Pi+1) + d(b+1) − r = Li + δ + d(aq+b).
```

Thus the number of final strides is the entire next integer. The observer
moves until the event without tallying those strides. The physical stock
supplies the additive term. The measured bounded opcode sets the slope,
so the observer still contributes to the arithmetic.

## Checks

With `G=4, d=2, i=0`, both tables have multiplier zero and a stop in
residue one. Changing only the constant of residue zero from 0 to 1
changes the physical punches from `(1,1,0,2)` to `(1,3,0,2)`.
All scans agree through the opcode. At tick 187,410 and site −87,230
the first table reads low and the second reads high. The latter's
first low arrives at tick 187,440. This is a change to the initial
periodic stock. Neither run has any interventions.

The Lean developments
[`Charged`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainCharged.lean) through
[`ChargedScan`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedScan.lean)
prove the unbounded result for every fitting table and the exact paired
sample. The optional unit tests check arithmetic pulse trains separately.
The native replay reads actual cells in five cases, including both
payments, a stop, and the same `2q+1` line producing 3 and 5 from 1 and 2.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged
```

The sample schedule for the native replay is prepared independently for a
single forward propagation. The event observer receives only a cell lookup
and the two format dimensions. This result alone covers one transition.
An autonomous local Rule 30 mechanism for placing and reusing the probes
remains open.
