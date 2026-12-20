# A resettable counter and separate operand and query regions

One Rule 30 orbit can maintain a count that grows beyond any preset
bound. A zero instruction clears the count and a one increments it.
A separate comparison experiment loads an operand and a query into
**disjoint parts of the initial row**. At each problem size the answer
comes from the same physical site at the same tick for every valid pair.

For 0 ≤ q ≤ i ≤ N, the comparison answers whether i equals q. The guard
q ≤ i matters. Overdrawing a counter can give a spurious answer. For
example, the exact inverse-scan replay gives 1 for N=2, i=0, q=1.

This is a one-way memory result. A decoder that receives the entire
query region still needs at least N+1 distinguishable summaries of the
operand region. The comparison consumes the count. The experiment does
not supply autonomous branching back to the counter or a physical halt
alarm. Its observation time and site depend on N.

## Run the examples

```sh
lake build Rule30.BobbinRelayRailCountCapacity
python -m research.bobbin.relay.bobbin_relay_rail_count -n 3
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_count.py
```

Each backward step in the replay uses a parallel prefix of the carry
transducer over a bit-packed window. The Lean proof places every stated
sample on a forward Rule 30 orbit using prefix periodicity. Tick counts
are exponential, so the script evaluates those identities directly.

## A count in a vertical profile

At tick t ray i means physical site t−i. A
[vertical profile](PROFILE.md) at cut n records the carries entering
the next ray from successive inverse scans. Write U for the seven
trits 0212020. Count k means **k+1 copies of U followed by a hot trit
2**, with arbitrary deeper arrivals. The apparent bit after eight
scans on ray n−1 is 1 precisely for count zero.

For a fixed count k, the sample at depth 8+7r is 0 for every r below
k and 1 for r=k. The depth is an inverse-scan index. It is observed
at an appropriate later physical return. A sample beyond the marker
has no guarantee.

The 28-ray word 0x30f4c3d increases the count by one without any
additional scans. Sweeping a complete pulse through the word
reproduces the pulse and the word. The terminal hot trit leaves a
different word whose next seven outputs are forced. The proof
discards four synchronizing sites at each layer.

## Operations

| Operation | Rays | Scans | Effect |
| --- | ---: | ---: | --- |
| Append the 28-ray wave | 28 | 0 | k becomes k+1 |
| Probe | 32 | 8 | Raw positivity bit, preserve k |
| Binary instruction | 60 | 8 | Increment on 1, clear on 0 |
| Spend | 4 | 8 | k becomes k−1, requires k positive |
| Dispatch | 15 | 8 | Select a five-state register from the zero test |

The probe leaves a four-ray header followed by the 28-ray wave.
For a positive count the header is 3, which recovers the previous count
minus one before the wave adds one back. For zero it is 2, forcing a
single hot trit before that wave reconstructs count zero. Replacing
just the first bit of the generated header by zero clears any count.

A binary instruction first appends the 28-ray wave. Its count is
therefore positive and the entering eight trits are known. A fresh bit
selects the 3 or 2 header on the next update. The two commands have
identical cost and preserve the rest of the instruction stream.
Repeated increment uses the literal period-14 word 0xc3d as the left
exterior. Any finite set of reset instructions needs only a finite
initial patch of that wave.

For the input stream 11101110 the successive counts are
0,1,2,3,0,1,2,3,0. In a diagnostic copy that inverts only contact 3
at its read, the counts become 0,1,2,3,4,5,6,7,0. At step j the read
for unary index r occurs at tick 2^(67+60j)−(8j+8+7r) on ray 6+60j.
The control for the next operation is on ray 35+60j at the r=0 date.

The dispatch instruction uses a different 15-ray mask, 0x552d, after
the first five scans. Depending on the zero test, the next three
scans write 0x2c69 for zero or 0x2c72 for positive. Replacing only
offset 4 of this contact forces the controller into label 3 for a
low or label 2 for a high. A fresh instruction subsequently gives
XOR, OR and AND of the zero predicate with its operand at offsets
6, 7 and 11 of the new register. Offsets 9 and 15 are zero and
positive flags. Any further [five-state program](RAIL.md) can follow.

## A common output for all queries of one size

The first 18N commands load 9(N+i) as the final number of consecutive
increments. The first 9(N−i) commands are resets, the rest increments.
Then 9(N+q) spends leave 9(i−q). Dispatch selects the zero flag.
The remaining offset in time and space is corrected using only
identity operations.

* The selected labels both survive each group of three dark rays.
  Add 828q such rays in total.
* Twenty-four ordinary P instructions return every controller state.
  Repeat that group N−q times.
* Read register offset 9 after one more P instruction.

For every pair at size N the final sample is at tick
2^(58+1980N)−(288N+11), on ray 31+1980N. The site is tick minus ray.
The initialized row is blank outside rays 0 through 57+1980N.
Rays below 7+1080N depend only on i, the remaining rays only on q.

For any i less than j the same query q=i produces 1 on operand i and
0 on operand j. Both cases respect the guard. Any fixed summary
shared by those operands would force the same answer. This proves
the N+1 lower bound, even for an arbitrary decoder with full knowledge
of N and the query. No complexity bound on that decoder is needed.

## Lean proof map

* [Windows](../../../Rule30/BobbinRelayRailCountWindow.lean),
  [plate](../../../Rule30/BobbinRelayRailCountPlate.lean) and
  [growth](../../../Rule30/BobbinRelayRailCountRise.lean) define and
  check the pulse and marker invariant.
* [Stock](../../../Rule30/BobbinRelayRailCountStock.lean),
  [seed](../../../Rule30/BobbinRelayRailCountSeed.lean) and
  [physical samples](../../../Rule30/BobbinRelayRailCountPhysical.lean)
  give an alternative 36-ray grow and a seven-scan decrement on the
  same periodic wave. Choosing between these operations is a choice
  of observation schedule.
* [Shift](../../../Rule30/BobbinRelayRailCountShift.lean),
  [reset](../../../Rule30/BobbinRelayRailCountReset.lean) and
  [edit](../../../Rule30/BobbinRelayRailCountEdit.lean) establish the
  probe and the two equal-cost commands.
* [Feed](../../../Rule30/BobbinRelayRailCountFeed.lean),
  [run](../../../Rule30/BobbinRelayRailCountRun.lean) and
  [causality](../../../Rule30/BobbinRelayRailCountCausal.lean) compose
  these commands on one unmodified orbit and test a single intervention.
* [Dispatch](../../../Rule30/BobbinRelayRailCountDispatch.lean),
  [branch](../../../Rule30/BobbinRelayRailCountBranch.lean),
  [physical readout](../../../Rule30/BobbinRelayRailCountDispatchPhysical.lean)
  and [comparison](../../../Rule30/BobbinRelayRailCountCompare.lean)
  provide the controlled handoff and guarded spend.
* [Alignment](../../../Rule30/BobbinRelayRailCountSynchronize.lean),
  [fixed output](../../../Rule30/BobbinRelayRailCountSocket.lean),
  [disjoint inputs](../../../Rule30/BobbinRelayRailCountSplit.lean)
  and [capacity](../../../Rule30/BobbinRelayRailCountCapacity.lean)
  give the common physical experiment and one-way lower bound.
