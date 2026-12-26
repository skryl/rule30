# Charged rewrites and the next physical instruction

A [Route](CARRIER29_RIM_DUET_ROUTE.md) marker can control a new
write, with the resulting bit controlling how much time the next
instruction takes. There are two ways to continue. One tests the
sum and starts a fresh count. The other keeps the old count in the
arrival time while the marker changes many times. Both run on an
ordinary Rule 30 orbit with all instructions present at time zero.

## Two histories that end in the same state

Start the marker low. Read a literal `b`, overwrite the marker by
`(!marker) AND b`, then charge one unit if the new marker is high.
Repeat this pair of operations for each of four bits. Both examples
contain exactly two high literals. They finish with the same marker.

| Literals | Marker after each write | Charges | Second guard | New count | Stationary alarm |
| --- | --- | ---: | ---: | ---: | --- |
| 1100 | 1000 | 1 | 0 | 1 | Silent forever |
| 1010 | 1010 | 2 | 1 | 0 | Tick 2,057,977 only |

The next guard tests whether the count reached two. Its high operand
is at site 301,999 at tick 18,860. A 199-ray bridge turns the result
into a marker. A write with literal one complements that marker and
the complemented raw output appears at site 301,758 at tick 19,581.
Charging that new state produces the last count. A 193-site stationary
detector at −194 responds to zero. There is no edit, restart or reader
between the first charges and this response.

The [witness proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerWitness.lean)
checks both raw cells and the detector. Its detector proof covers
**every** tick. The
[AVX-512 replays](carrier29_rim_duet_feedback.py) check both complete
initial rows, all candidate counter and marker dates, and the detector
at the predicted reporting tick and its two neighbors. Replays without
`--alarm` only build the west needed for the moving register checks.

## The feedback mechanism

The [instruction proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunner.lean)
works in every phase of the 29-tick clock. A write consumes 763 rays
and 573 ticks. A charge consumes 481 rays and either 344 or 373 ticks,
preserving the marker. Thus earlier results are available in the delay
even after a later instruction has overwritten the marker.

The [guard](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerFeedback.lean)
uses the [Duet bridge](CARRIER29_RIM_DUET_BRIDGE.md). For a nonzero
test it starts the Duet in phase one. To test for two or more it adds
one to the incoming count and uses phase zero. The latter guard sees
a pending count exactly when the original count reaches two or more.
In both cases the physical high becomes the next program's initial
marker. Each write
and charge operates on the current state. A release converts the new
delay into another counter, with its continuation intact.

An [arbitrary finite sequence](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerProgram.lean)
of these blocks can finish at the [stationary zero detector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAlarm.lean).
Its launch uses at most 34 [neutral slots](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAlign.lean)
to align the fixed checkerboard and period-35 exterior phases.
The installation computes a common prehistory from the block layouts
and the counter input length. It does not use the intermediate counts.
The large final dock is timed by those dimensions.

A different installation repeats any nonempty list of these blocks
forever. The [fixed-point construction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStock.lean)
stabilizes each finite prefix of the initial stock. The
[return proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerInfinite.lean)
establishes eventual spatial periodicity and every subsequent test on
this one orbit. The period bound can be exponential in the size of a
fixed controller.

For a [two-positive-count example](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerToggle.lean),
test for two, then execute `1+01+`. Here 0 and 1 are writes and
`+` is a charge. Count one becomes two and count two becomes one.
The count never reaches zero. Start with two input slots, one high
and one carrying a bit b. For every j from zero onward the guard is

```
tick  = 8458 + 10175j
site  = −1986 − 3917j
value = b XOR (j mod 2).
```

Six-visit AVX-512 replays read 010101 and 101010, including the raw
result of the following write on each visit. These are moving probes.
The bound on the number of visits applies only to the replay.

## Keeping earlier magnitude through later writes

The [short stream](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerLoop.lean)
uses 3,251 rays per record. After a finite prefix a fixed western
word repeats forever. At each cut the first departure carries the
new state. A high state costs two additional periods. In the all-one
tail the marker alternates and the accumulated delay grows without
bound. This delay survives even though the header keeps changing.

A [second format](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerRead.lean)
scales the charge to the price of one two-bit table entry. Start with
a counter word w, an initial marker a, a word u of fresh literals,
and a terminal literal b. With H₀ = a and Hᵢ₊₁ = (!Hᵢ) AND uᵢ,
the stationary command index is

```
2 weight(w) + sum of H₁ through Hₙ + ((!Hₙ) AND b).
```

A record occupies 119,455 rays and takes 87,000 ticks plus 4,350
when its new state is high. Twenty dummy entries per record pay for
the common displacement. Only the word lengths enter this correction.
The [board](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBoard.lean)
has fixed absolute exterior phases. The first of the two
[Fan words](CARRIER29_RIM_DUET_FAN.md) at −480 identifies the
response at any tick from zero. Its selected bits p and q generate
`!p` at −606 after 445 ticks and `(!p) AND q` at −1571 after 2,639.

For the two histories above, take an empty counter input, set a and
b low, and supply entries 00, 11, 01. The first row selects index 1
at tick 1,268,354. The second selects index 2 at tick 1,283,318.
Their later command results are respectively zero and one. The
[AVX-512 checks](carrier29_rim_duet_runner.py) scan both words at
every earlier tick. Additional unused entries cover every possible
count of this input size.

## Adding a sum of products to an earlier count

For every literal pair p, q, load the four writes p, 1, q, 0.
A low incoming state becomes p, !p, p AND q, 0. Charging every
state gives exactly 1 + pq. The [sum-of-products proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerDot.lean)
uses one dummy table entry per pair to absorb the fixed charge.
For an earlier input word w the remaining command index is

```
2 weight(w) + Σ pᵢ qᵢ.
```

This works for arbitrary lengths of w and the operand vectors.
The old count and all pairwise products enter the same physical
delay. The selected command acts with the two fixed offsets above.

To test the sum directly, charge only after the third write of each
pair. The new counter now holds exactly the number of simultaneous
ones. Either guard can drive a subsequent complement, charge and
release. The final all-time detector fires exactly when the sum
meets the chosen threshold of one or two. The [loader and replay](carrier29_rim_duet_product.py)
accept separate operand vectors. Computing the dot product is only
part of the check after the replay.

## A counter that survives the writes

The [stationary version](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStation.lean)
uses 36,076 rays per panel. Beginning at tick 1,470, sample sites
−606 and −605 every 36,076 ticks. This is an **externally clocked**
receiver. No all-tick exclusion is claimed for these two sites.

A panel updates the previous marker a to `H = (!a) AND b`.
It takes 26,593 + 841H ticks. Relative to the sampling grid its cost
is 327 − 29H clock periods of 29 ticks. A pending count K therefore
remains physically present after many writes. At panel j, if the
total cost so far is C ≤ K, the departure comes 29(K − C) ticks
after that sample. Every earlier sample at these two sites was 00.
When K = C the marker is present at the sample. The next gate
physically consumes it regardless of whether the sites are observed.

Five [balanced panels](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerPanel.lean)
store the independent pair p, q as the literals `p, 1, q, 1, 0`.
With an incoming low marker their successive states are p, !p,
p AND q, !(p AND q), 0. They charge exactly twice, so every record
consumes 1,577 units of residual count. The first two panels together
take 54,027 ticks regardless of p. Their live output !p enters the
write with literal q. The raw complemented result is NAND.

Let T be the first nonzero sample. The [explicit table](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStationTable.lean)
has fixed period-180,380 and period-35 exteriors. For an input word w
and a list with a record at every possible input weight, record
`weight(w)` is the one that arrives at the station. The loading
uses 24 passive records per input bit and 1,577 copies of w, with
constant padding. These operations are linear in the explicit data.

| Tick | Physical site | Value |
| --- | ---: | --- |
| T | −606 | 1 |
| T + 573 | −796 | !p |
| T + 54,600 | −18,921 | !(p AND q) |

The [AVX-512 replay](carrier29_rim_duet_station.py) checks all
four literal pairs. With input `1` and records `01, 11`, the first
125 two-cell samples are 00. The next is nonzero at tick 4,510,970,
and site −18,921 is low at tick 4,565,570. The pulse passes through
the earlier records. Selection identifies which complete operation
reaches the indicated sites, without suppressing those other visits.

## Returning the old magnitude after a debit

A [returning instruction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAdd.lean)
reads the old zero bit without consuming the count k. After a list
of charged writes the full counter is available again. A fixed debit
d gives k + Σpq − d when the sum before subtraction is at least d.
The [repeated supply](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerReserve.lean)
can balance the clock period against the spatial advance, keeping the
zero read at one physical site.

In the [7,333-tick example](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerSpend.lean),
the old count starts at 17,688m. Each visit computes pq, charges that
bit and debits 67. The next count is k − 67 + pq. For each fixed
controller p, q the two exteriors have fixed absolute phases across m.
Read site −469 at ticks 1,025 + 7,333j. It stays low until the first
high at j = 264m for pq = 0 or j = 268m for pq = 1.

These are clocked observations. The result covers the full interval
through exact depletion. The debit theorem requires sufficient funds.
There is no automatic branch from underflow to a new instruction.

## Scope

The feedback guard consumes all but one threshold bit of its input.
A fixed repeated program can only generate bounded new counts.
The stream that preserves unbounded delay still consumes new western
space. It does not provide random access to an already written
instruction. Supplying a finite program, an exponentially bounded
period for a fixed controller, or a coordinated moving readout does
not establish universality.

## Reproduce

```sh
make orbit_fast preload_fast hidden_tile_pin
python3 -m research.general.lamp_stop.carrier29_rim_duet_feedback '' 1:1+0+1+0+ 2:1+ --alarm
python3 -m research.general.lamp_stop.carrier29_rim_duet_feedback 0 --toggle 6
RULE30_FEEDBACK_DOCK=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_feedback
RULE30_RUNNER_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_runner
RULE30_PRODUCT_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_product
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerDot
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerSpend
RULE30_STATION_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_station
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStationTable
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerWitness
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerToggle
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBoard
```
