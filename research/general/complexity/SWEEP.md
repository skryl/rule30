# A zero test that chooses the next state

**Arbitrary programs at widths 3, 6, 10 and 30 run on one Rule 30 orbit.**
A vertex chooses its destination using one input bit. Two different
states can merge. On each visit a physical counter test controls the
following arithmetic. The tick and output location depend only on
the number of layers d and the chosen machine.

| States | Counts preserved by the test | Trigger ticks | Output tick | Output site |
| --- | --- | ---: | ---: | ---: |
| [3](../../../Rule30/ComplexityThree.lean) | 0 through 5 | 292 | 88,140d + 13 | −40,518d − 13 |
| [6](../../../Rule30/ComplexitySix.lean) | 0 through 11 | 306 | 307,260d + 13 | −141,312d − 13 |

The [ten-state scan](DRIFT.md) uses a separate coding method. It only
needs 19 selected counts and the sensor can change their values. A
layer takes 2,005,560 ticks. The [thirty-state scan](THIRTY.md) needs 59
selected counts. Its sensor takes 30,252 ticks and a whole layer takes
207,832,320 ticks. The [clock spacer](SHIELD.md) provides
independent inputs at widths 10 and 30 at exponential cost. Keeping
the inputs independent with polynomial cost remains open for these scans.

The [larger count-preserving trigger](../../../Rule30/BobbinLogicTailPrimeWeightTwelve.lean)
uses 450 rays in total. Its 162-ray active region was found by looking
for two states, one pulse period apart, differing in only one ray.
[The checker](../../../Rule30/BobbinLogicTailPrimeWeightRange.lean)
verifies the resulting response separately for every allowed count
and every continuation.

On the smaller machine a [physical test](../../../Rule30/BobbinLogicTailPrimeWeightTrigger.lean)
receives one particular marker behind zero through five clock pulses.
After 292 ticks it returns the same number of pulses, followed by a
marker indicating whether the count is zero. The rest of the prepared
row is available for use. A following arithmetic instruction acts on
that marker without a measurement or edit.

In both constructions the final cell is high if and only if the last
state is zero. Each row has been clipped to the light cone. The proofs
allow the initial packing to combine input bits. The [independently wired five-state machine](POSITIVE.md) still
gives our strongest general lower bound for ordinary prediction.

A [finite transmission bound](WINDOW.md) rules out polynomial
preparation by one specific method of repeatedly installing
count-preserving tests. It requires exact Q transmission across
the field on arbitrary suffixes and allows different fields at
different ages. A [second bound](WINDOW.md#sparse-counts-and-changed-outputs) covers
count-changing tests when both responses return every continuation.
A third [classification](WINDOW.md#bounded-output-or-translation)
dispenses with the placement assumption. For fixed time and width,
a continuation-independent field that restores every supplied
continuation either has bounded outputs or simply adds a constant
for each fixed incoming bit.

## A countdown represents a state

A program has n states per layer. Each vertex asks for one input bit.
It has two fixed destinations in the next layer. Multiple branches can
lead to the same state. Start in state 0, visit one vertex per layer
and accept at state 0 in the final layer.

Scan **all** vertices of a layer, in numerical order. If the current
state is x, start the counter at x. At vertex j there are n−1−j
vertices left to visit.

* With a positive count, subtract one.
* At zero, choose destination y with this vertex's input bit. Reload
  the counter with n−1−j+y.

Exactly one vertex takes the second action. The count reaches zero
at j = x. The reload includes just enough extra counts for the remaining
vertices. After the complete scan the count equals y.

For example, take n = 3, enter at state 1 and choose destination 2.

| Vertex | Count in | Action | Count out |
| --- | ---: | --- | ---: |
| 0 | 1 | Count down | 0 |
| 1 | 0 | One vertex left, next state 2 | 3 |
| 2 | 3 | Count down | 2 |

Every test sees a count below 2n, regardless of program length.
[Lean verifies the invariant and the whole scan](../../../Rule30/ComplexitySweep.lean).
This route needs just one known incoming marker at each zero test.
The [adjacent switch route](SWITCH.md) instead needs the zero test to
exchange two possible incoming markers.

## Compiling one vertex

Use the [signed controller](../../bobbin/relay/TWENTY_THREE_LOGIC_FLOW.md).
It holds one bit and a nonnegative count. Each instruction reads one
literal and can change the count by −1, 0 or +1. Write L and H for
the destinations selected by 0 and 1 respectively.

1. Receive the bit indicating zero from the trigger.
2. While retaining that bit, conditionally add n−j+min(L,H) units.
3. Use the input bit once. Keep the control high only if it was high
   and the destination is the larger one.
4. Conditionally add |H−L| units. Pad the two runs of additions with
   inactive steps to give exactly 2n steps in total.
5. Subtract one and clear the control.

The final debit is legal even on the last vertex with destination 0.
[Lean checks the two tables and absence of underflow](../../../Rule30/ComplexityBoost.lean).
Each vertex costs one trigger and 2n+2 controller instructions. At
n = 3 the eight controller instructions take 29,088 ticks and the
trigger takes 292. The count choice is internal. The program ends with
one raw zero probe, which accounts for the final 13 ticks.

## What it would take to reach L

Polynomial length, polynomial width deterministic branching programs
characterize nonuniform deterministic logspace. A program can be
evaluated by storing its current layer and vertex and consulting the
selected input bit. In the reverse direction, a halting deterministic
logspace computation has only polynomially many configurations at a
given input length. Use a layer per step, with a vertex for each
configuration and two destinations corresponding to the scanned bit.
Make the halting states absorbing and send all accepts to vertex zero.

Two physical conditions would yield **L-hardness of ordinary prediction
under nonuniform positive projections**. Neither is assumed as an axiom.

* [Range](../../../Rule30/ComplexityTrigger.lean). Provide a trigger
  at each width n, with polynomial cost. Its incoming marker is always
  false. It must preserve all counts below 2n and deliver an actual
  control bit for the next instruction. The larger count-preserving trigger covers n = 6. With a [changing numeric code](DRIFT.md), this range condition can be weakened.
* [Wiring](../../../Rule30/ComplexityLayout.lean). The precomputation
  of a later field must keep earlier and later variable inputs independent.
  One sufficient condition uses fixed time-dependent tiles which pass
  a known number of clock pulses to the rest of the row. The field
  preparation may vary with the vertex number. No input bit enters
  this condition.

[The conditional conclusion](../../../Rule30/ComplexityBranching.lean)
places either a constant or an original input bit at every initial site.
Its time for d layers is dn times the cost per vertex, plus 13.
This is a finite prediction problem. There is no unbounded program loop
or autonomous halting alarm in this construction.

## Replay and check

The driver supplies the zero test in software and evaluates the same
signed instruction tables as the proof. Its three-layer example accepts
odd parity. The three digits per layer show counts after successive
vertices. Tests also compare larger widths against direct branching.

```sh
python -m research.general.complexity.sweep
python -m unittest tests.python.general.test_complexity_sweep
lake build Rule30.ComplexityThree
```

## Physical replay and the wiring test

```sh
make preload_fast orbit_fast
python -m research.general.complexity.three 101
python -m research.general.complexity.three --six 101
python -m research.general.complexity.three --audit
python -m unittest tests.python.general.test_complexity_three
lake build Rule30.ComplexityRange Rule30.ComplexitySix
```

The [physical driver](three.py) sets only the starting row. The
inverse runner undoes fixed boundary histories to install the chosen
commands. The forward runner then samples each marker after its trigger
and reads the answer. Neither readings nor intermediate counts go into
the installer. These samples can be omitted without changing the run.

The six-state example is a two-layer multiplexer. Bit 0 picks the
state 4 or state 5. Those states read bit 1 or
bit 2 respectively. On 101 the first reload sets the counter to 10.
The following visits reduce it to 5 at the end of the first layer.
The second layer reaches zero at vertex 5, where bit 2 selects the
accepting state. At tick 614,533, site −282,637 is high. The initial
patch has 897,171 cells. All eight runs gave the expected results
00110101 in binary input order. All 96 count and control checks passed.

On the three-state parity example, all eight assignments gave the expected
parity at site −121,567 after 264,433 ticks. The 72 intermediate
marker checks also passed. The following counts are measurements on
the eight 386,001-cell initial patches, with the same layout and times.

| Initial sites | Count |
| --- | ---: |
| Vary with one or more of the three bits | 288,911 |
| Depend on at least two bits | 221,914 |
| Depend on all three | 94,745 |

A site depends on a bit when flipping just that bit changes the site
on at least one assignment. For example, at site −92,503 the eight
assignments in order 000 through 111 produce 10011001. This is
equality of the last two inputs. Consequently even a projection
allowing complements fails for this particular encoding.

The following mathematical limits apply to different parts of the scan.

* [Duration](WINDOW.md#linear-trigger-time-with-unrestricted-preparation)
  forces 24n < 95d + 880 for every n-state trigger taking d ticks,
  with arbitrary preparation. The proof compares incoming and outgoing
  pulse trains on a single execution at count 2n − 1.

* The [three-state trigger saturates](../../../Rule30/BobbinLogicTailPrimeWeightTrigger.lean).
  It reports zero correctly on **every** count but returns min(count,5).
* [Time alignment](../../../Rule30/ComplexityPhase.lean) rules out the
  whole-pulse layout for the first 292-tick trigger. A test suffix with
  one high bit at ray zero has a last high at ray 2t after t steps,
  whatever the incoming boundary history. Restoring all suffixes by
  undoing k whole pulses therefore requires exactly 12k ticks.
  The 306-tick version has the same obstruction. The
  [456-tick test](../../bobbin/relay/TWENTY_THREE_LOGIC_ALIGNED.md)
  through count four does preserve a fresh input in the next command.
  Even with a whole-pulse duration, the
  [original layout](../../../Rule30/ComplexityWindowLayout.lean)
  works for at most 94 vertex slots for any such trigger. This
  restriction does not cover a joint placement with correction blocks.
* [Range](../../../Rule30/ComplexityRange.lean) forces a growing field.
  A w-ray trigger serving n states must have 2<sup>w</sup> ≥ 2n. Under a pure
  pulse train the field cannot return to its initial contents at any
  positive count below 2n. Such a return would make the positive case
  give the zero-case marker, since the earlier pulses have just elapsed.
  Every w-ray field returns after at most 2<sup>w</sup> pulses by the
  [triangular permutation argument](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldFixedPower.lean).
