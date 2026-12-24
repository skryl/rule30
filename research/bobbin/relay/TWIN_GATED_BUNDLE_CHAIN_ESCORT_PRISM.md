# Two moving sensors with one finite control

One fixed transition table recognizes two-counter termination on
encoded Rule 30 rows. On every step the table receives **one bit from
one sensor**, or two adjacent bits from the first sensor at a guard.
It never compares positions, dates or separated bits. Both sensors
advance by fixed displacements selected by that table.

A raw low on the second sensor supplies the return decision that needed
an external line in [Dwell](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL.md)
and a window in [Beacon](TWIN_GATED_BUNDLE_CHAIN_ESCORT_BEACON.md).
Even the simultaneous Beacon pin is unnecessary. The second sensor
reaches the physical front from the side with unspent stock.

**The control is shared over an unbounded distance.** The position of
each sensor changes at speed at most one. The state of their common
controller can still affect the other sensor immediately. No signal
carrying this decision across the gap inside Rule 30 is known. The
theorem concerns this external reader and leaves Rule 30 universality
open.

[A comparison with a single moving marker](TWO_PROBE_WALL.md)
shows that shared control can already recognize all two-counter
termination on a very simple field. The comparison changes the
control table while keeping the two-arm geometric constraints.

## The transition table

Use (tick, ray) coordinates, with physical site 408 + tick − ray.
Every input starts at tick 31665 with rays 46413 and 0. These are
fixed positions reachable from site 408 at tick zero. The stored
control has one of 45 modes and one of 24686 phase values. There are
at most 1110870 states, including unused slots.

| Mode | Reading | Action |
| --- | --- | --- |
| Guard | Two adjacent first-arm cells | Continue on 11. Halt on a near low. On 10 in near, far order begin a wait group. |
| Wait | First arm | Scan up to 18 pins per group. The first high starts the return. |
| Back | Second arm | Repeat one stride while high. On a low, start the direction reads. |
| Hear | First arm | The first low among five pins chooses the new guard stride. |

The five first-low indices select directions 2, 3, 18, 12 and 6.
The guard and wait slots, step lengths and phase changes are in
[Control](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismControl.lean)
and [Walk](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismWalk.lean).
The guard reports a genuine terminal contact as 01 in near, far
order. In the Python replay, a pair in increasing site order is
written far first.

The table gives the next state and three nonnegative displacements.
Each arm's ray increment is at most twice the tick increment. On the
fixed interpreter every transition takes between one tick and
2844395021644848000000000000 ticks. The bound applies separately
to every table entry. There is no limit on the number of transitions.

## Why the second sensor turns at the right time

Write L = 24686 and W = 543348. The frame coordinates R and τ
describe a base point at tick 15 τ and ray W R. In return mode the
first sensor has a constant 45410-ray offset, and the second has ray
W F at the very same tick. The invariant is

```text
F = ceil((2 τ − 24685 R) / L).
```

No division of an unbounded number is performed by the controller.
For a stride of r frames in t pulse units, add 2 t − 24685 r to the
old phase. Its quotient by L gives the second arm's frame increment.
The remainder supplies the next phase. Everything in this calculation
is bounded, so it can be tabulated once. The initial phase is L − 1.

As in Dwell, let T = 24000 d, D = T (d + 1), B = 42 D and C = 42 T d.
Use Beacon's padding so that every argument is 21 modulo 147.
Write the initial argument as 21 i. Take the moving-frame row after
15 c ticks of Dwell's loader for argument i, where c = C i / 2.
This leaves c front units, the same western stock and a blank eastern
tail. Start the guard in strides of 21 B − C frames, each costing
L (21 B − C) + C / 2 pulse units. Its first split follows i steps.

At a later live argument j with successor n the selected delay w and
direction h satisfy h n = 42 j + w. The first high of the wait group
launches the repeated return stride (r,t) = (1,L−2). If g strides
remain before the correct turn, the two arms satisfy

```text
τ + c = 24685 R + g
L F + c − τ = g + e,       0 ≤ e < L.
```

The quantity on the second line is the **actual unspent front count**
at the second arm. A positive g guarantees a high. At the desired
turn R + 2 c = 2 D h n. Pad the original table to 12343 labels
before applying Beacon's code. Then L divides 2 D, so e vanishes
there and the second arm reads a low. This proves the switch without
any comparison to a reference. Direction recovery on the first arm
and the next first split repeat the same construction.

At that instant the distance between the arms is

```text
45410 + 543348 (R + 2 c) / 24686.
```

It exceeds 40000000 d j. Thus the second arm has passed beyond the
whole repeated region of the [Dwell bound](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL_FENCE.md).
The distance grows without bound on an infinite live run.

## Scope and checks

The fixed 719-label interpreter uses d = 10886526 after both padding
steps. The western period is 64910840578775258505984000 cells.
In the Lean namespace `Escort.Prism`, `finiteControl`, `singles`,
`forward` and `stopsOn` describe the controller. `transported`,
`turnSignal`, `flight`, `separation` and `cycle` give the physical
invariant and the complete transition. `outside` and `detector`
prove common exteriors and the equivalence for every source instance.

The arithmetic tests use all carry residues, a six-transition
five-label run and large synthetic arguments. The native test uses
three physical frames and a shorter loader. It checks two adjacent
return candidates with two initial front counts. At tick 555420
the arms are 588758 cells apart. The first-arm witness is high on
both runs. The second arm reads low for count 12342 and high for
12343, selecting Hear and Back respectively. The controller reads
only that second bit here. These are test fixtures for the return
transition. The huge full interpreter is checked by proof.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismCount
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_prism.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_prism
```
