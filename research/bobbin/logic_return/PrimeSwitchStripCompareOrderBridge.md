# Receiving a computed comparison far from its source

A second program can wait arbitrarily far west, receive the bit from
a running [comparison register](PrimeSwitchStripCompareOrderLatch.md),
and use it in a fresh conditional write. The new register has the
same interface, so any finite number of such transfers can be placed
on one initial row. Every station runs under ordinary Rule 30.

## A remote conditional write

Let a first station compare A and B. It starts its five-tick cycle
with Q = [A ≤ B] and an independent target U. The second station has
separate counts C and D and bits R and S.

```text
east                                                       west
compare A,B     Q travels and toggles    receive Q,1
U ← U XOR Q  ─────────────────────────→  Z ← R XOR (Q AND [D < C])
                                         S ← S XOR Z
                                         send Z to a further station
```

For each unequal pair A,B, swapping the two counts reverses Q while
keeping the receiving half-row and the entire schedule unchanged.
[Bridge.comparison and Bridge.sharedReceiver](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeUse.lean)
prove the writes and the shared preparation.

With C = 2, D = 1, R = S = 1 and U = 0 the independent replay reads

| A | B | Q at tick 221, site 3934 | Received at tick 2541, site 2542 | Z at tick 2762, site 2345 | Updated S at tick 2764, site 2360 |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 0 | 0 | 1 | 0 |
| 1 | 2 | 1 | 1 | 0 | 1 |

The first bit travels 1,392 sites in 464 cycles. Each five-tick cycle
moves it three physical sites west and flips it. There are no cell
interventions or reads that steer the simulation.

## Why the meeting works

Follow the receiver boundary east at unit speed. At tick t its first
two incoming sites are t+1 and t+2. The sites farther east determine
the entire future of this pair. The western preparation cannot affect
it. Conversely, a prescribed history of this pair up to tick T−1 lets
the compiler reconstruct the western half of the starting row from
the desired program at T. This follows by inverting the XOR in the
Rule 30 update, as proved in [Bridge.transfer](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridge.lean).

A sending port gives a launch tick N and westbound ray index J.
The source is shifted K sites east. For optional extra separation
d ≥ 0 the construction uses

```text
M = 14 (d + 1 + floor((14 + 15N + J)/112)) + (4N mod 14)
T = N + 5M
K = 2N − J + 8M
```

Up to N the boundary sees the period-14 wall. After N and through
T−2 it sees the common lead of the moving register. At T−1 both
incoming sites are zero. At T they contain Q and one because M is
even. Thus the reconstruction uses only N, J and d for its boundary
history. It never needs Q or the operations that produce Q.
[Bridge.traveling](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeLast.lean)
and [Bridge.delivered and Bridge.transit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeRoute.lean)
prove the history and the physical flight.

[Channel.reload](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgePort.lean)
restarts an arbitrary comparison program and the two-bit cycle.
[Bridge.linked](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeChain.lean)
iterates the construction. [Bridge.station, Bridge.sole and Bridge.literal](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeEvent.lean)
show that each intermediate write really occurs on the assembled row,
and that changing the initial input bit changes exactly one site.
The exterior remains the same period-14 wall on the west and zeros
on the east.

## Reproduction and limits

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeUse
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge
```

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge.py)
uses packed temporal columns for the inverse and checks every incoming
boundary pair, every in-flight five-tick register and the station gates
against forward Rule 30. The table is finite evidence. The Lean
arguments apply to any counts, padding and finite chain length.

Each station consumes a fresh prepared region. Separation grows
quickly with the previous launch time. The link transfers one bit,
and the number of stations is fixed at initialization. A reusable
unbounded queue, a data-dependent jump and a universal halt criterion
remain open.
