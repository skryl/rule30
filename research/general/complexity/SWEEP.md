# A zero test that chooses the next state

**Three states work in Rule 30.** A [physical test](../../../Rule30/BobbinLogicTailPrimeWeightTrigger.lean)
receives one particular marker behind zero through five clock pulses.
After 292 ticks it returns the same number of pulses, followed by a
marker indicating whether the count is zero. The rest of the prepared
row is available for use. A following arithmetic instruction acts on
that marker without a measurement or edit.

This gives an [unconditional simulation](../../../Rule30/ComplexityThree.lean)
of any finite three-state deterministic branching program. A program of
d layers takes 88,140d + 13 ticks. One cell at site −40,518d − 13
indicates that the final state is zero. The row has been clipped to
the light cone. The theorem allows the initial packing to combine input
bits. The [independently wired five-state machine](POSITIVE.md) still
gives our strongest general lower bound for ordinary prediction.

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
  control bit for the next instruction. The known trigger covers n = 3.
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
