# A geometric zero detector writes three bits

[The Lean theorem](../../../Rule30/DoubleTapeGappedPair.lean) `Direction.Gapped.machine.run`
takes arbitrary natural numbers `l,n`, a sign bit and three independent
data bits. One orbit carries two distances and a register with eight
possible values. There is one fixed sampling period of 1,034,240 ticks.
For every `m ≤ n` the following readings are certified.

| Reading | At sample m |
| --- | --- |
| Left magnitude | `l+m` |
| Right magnitude | `n−m` |
| Stationary cell 200 | `[l+m ≠ 0]` |
| Register on rays 186, 183, 180 | initial value B |
| Ray 200 after 1 more tick | `[m=n]` |
| Same register after 11 more ticks | B while positive, B ± 1 modulo 8 at zero |

The moving rays are relative to a fixed initial offset
`o = 202(512w+1)` with `w ≥ l`. Ray j at tick t means physical site
`o+t+j`. The initial left marker clears site `200+103424l` on the
period-101 stock. The right marker clears site `o+202+930816n` on
stock at phase 1928 relative to o. Varying n moves a single endpoint.
No instructions or zero flags are supplied during the run.

Each positive step restores the entire twenty-cell program and the
two geometric interfaces. At any such checkpoint, `Device.leftWrite`
and `Device.rightWrite` let a single external clear replace one
magnitude by an arbitrary smaller number. In `Device.compare`, the
original and shortened right inputs agree on all twenty program
cells through the selected earlier sample. At that sample the flags
differ and the resulting writes are hold versus signed update.

The transfer direction is fixed. The zero write is observed eleven
ticks after the last guaranteed checkpoint. Restoring this interface
after the write, or selecting a new instruction from the updated
register, remains open.

## Why the gaps matter

In the moving frame each cell updates by XOR with the OR of its next
two higher neighbors. For three adjacent cells at j through j+2, span
the four possibilities for the higher two while keeping the suffix
above j+2 fixed. Those higher pairs remain a permutation of the four
possibilities at every tick. Their OR has odd parity. Thus the XOR of
the four outputs on ray j flips on every tick, independently of the
common suffix.

[Direction.noAdjacent](../../../Rule30/DoubleTapeObstruction.lean) proves that
changing the common suffix cannot give a fixed odd numerical
difference between two such triples after equal elapsed times, with
j+2 the least significant bit. The two scenarios must agree initially
at j in each matched trial. In particular, hold versus signed unit
update on these adjacent data cells is impossible under these hypotheses.

A related [return bound](../../../Rule30/DoubleTapeEven.lean) applies on
arbitrary rows. If an upper region returns after an even time T, the
region extended by three lower rays returns after 4T. When the first
two rays both require a doubling, the four observations at T-spaced
times have the same parity relation as the four trials. Even T forces
the third ray to return as well. Consequently the successive highest
changed rays at dyadic times obey `r(k+2) ≤ r(k)−3`.

## Exact construction and replay

The [gate](../../../Rule30/DoubleTapeGappedGate.lean) uses data rays separated
by two helper cells. Pack rays 180 through 199 with ray 180 in the
least significant position. For B = a + 2b + 4c, the packed value is
`599190 + 64a + 8b + c` for increment, or `605954 + 64a + 8b + c`
for decrement. Rays 200 through 203 are `1,0,!hit,1`. The proof
checks all 1,024 cones, including every assignment of rays 204 through
208. The [arrival proof](../../../Rule30/DoubleTapeGappedArrival.lean) derives
these four bits from the traveling marker with arbitrary material
beyond the marker.

The [clock proof](../../../Rule30/DoubleTapeGappedClock.lean) verifies return
from ray 184 upwards after 129,280 ticks on the uninterrupted input.
The three-ray bound followed by one doubling covers all twenty program
cells. The [countdown proof](../../../Rule30/DoubleTapeGapped.lean) shows that
the marker leaves these cells undisturbed through its first zero sample.

```sh
lake build Rule30.DoubleTapeGappedPair
python3 -B -m unittest discover -s tests -p 'test_double_tape_gapped.py'
python3 -m research double_tape_gapped 0 1 7 --up
```

The last command samples the full light cone, using `orbit_fast` when
available. It measures the opening pair (0,1) and hold 7 → 7, then
the pair (1,0) and increment 7 → 0. For a one-cell intervention try
`python3 -m research double_tape_gapped 0 1 7 --up --shorten 0`. The increment
then occurs at the opening sample.
