# Thirty states on one orbit

[The theorem `Drift.thirty`](../../../Rule30/ComplexityThirty.lean)
covers every finite layered branching program of width 30. At each
layer every vertex can ask a different input question and choose
between any two destinations. Paths may merge. Start at vertex zero.
For **d layers**, the final vertex is zero exactly when one ordinary
Rule 30 cell is high.

| Quantity | Exact value |
| --- | ---: |
| Output tick | 207,832,320d + 13 |
| Output site | −95,607,480d − 13 |
| Logical countdown values | 0 through 58 |
| Largest count entering the sensor | 917 pulses |
| Sensor cost per vertex | 30,252 ticks over 45,384 rays |
| Signed instructions after each sensor | 1,897 |

The initial word is finite with zero exteriors. Each sensor supplies
its own control and count to the following instructions. The program
has no edits, reloads or intermediate readings. The initial preparation
does use inverse evolution. The [ten-state example](DRIFT.md) shows
how this method can combine multiple variables at one initial site.
The thirty-state theorem makes no independence assumption on those sites.
A [second construction](SHIELD.md) keeps each initial site constant
or equal to a single input bit, at exponential cost.

## Following a branch

Scan the vertices of each layer in order. An active vertex j choosing y
reloads the logical countdown to 29−j+y. Each skipped vertex subtracts
one. This needs 59 positions because the largest possible reload is 58.

The device stores logical i as a physical pulse count p(i). The first
eleven counts in order are 0, 13, 24, 39, 51, 56, 74, 99, 119, 129, 14.
The active sensor changes this count. A fixed correction depends on
one of four labels it emits.

| Incoming logical position | Count after correction | Control |
| --- | --- | --- |
| 0 | 5 | 1 |
| i > 0 | p(i−1)+31 | 0 |

At an active vertex, add p(29−j+y)+26. At every vertex subtract 31
and clear the control. The signed instruction sequence conditionally
adds the smaller possible amount first. One input bit determines
whether to add the difference. Padding keeps every vertex the same
length. The [general proof](../../../Rule30/ComplexityDriftProgram.lean)
covers arbitrary destinations and absence of underflow.

For example, vertex 0 can jump to 29. The sensor gives 5 and an active
control. Add 943 and subtract 31, obtaining p(58) = 917. The next
sensor receives 917, produces 885 and a clear control. Subtracting
31 gives 854, exactly p(57). After all 29 skipped vertices, the
counter holds p(29) = 57. It reaches zero at vertex 29 of the next
layer. The ordering of physical counts need not be monotone.

## How Lean checks a large field

Ray n at tick t means the ordinary cell at site t−n. At a cut the last
two raw bits encode a three-valued signal. One pulse is the sequence
`200212201220`. The checker encodes a chronological string in base four
with digits 0, 1, 3, starting at the least significant end.

1. [The entrance](../../../Rule30/ComplexityThirtyEntrance.lean) carries
   any incoming count, extends a 40-symbol marker to 2,100 symbols,
   and exposes the next section. It takes 11,676 ticks and 18,824 rays.
2. [The active section](../../../Rule30/ComplexityThirtyActive.lean) takes
   10,116 ticks and 13,046 rays. Lean verifies a common preamble and
   the precise pulse count and label that follow for each of the 59
   positions. All cases share one set of
   [initial bits](../../../Rule30/ComplexityThirtyData.lean).
3. [The corrector](../../../Rule30/BobbinLogicTailPrimeWaveBalance.lean)
   takes 8,460 ticks and 13,514 rays. It adds 0, 0, 137 or 10 according
   to the label. Only the second label sets the control. The proof
   returns the required continuation to the next operation.
4. [The assembled program](../../../Rule30/ComplexityThirtyProgram.lean)
   uses the same orbit throughout. The final theorem supplies all the
   cases required by the assembly from kernel-checked reductions.

The [whole-row checker](../../../Rule30/ComplexityHorizonCheck.lean)
uses shifts, XOR, OR and masks to update many rays at once. Once the
known input ends it discards the rays that may depend on the missing
continuation. A high first ray shields the next one for that tick.
[Lean proves the trimming rule](../../../Rule30/ComplexityHorizonWindow.lean),
so the checks cover every continuation, including the actual next
instruction.

## What remains

The width is fixed and the cost per layer is much larger than on the
ten-state board. A family at polynomially growing widths needs a
polynomial bound on the physical cost and a sufficiently weak initial
input encoder. These are independent obligations. The [graph
construction](REACH.md) already allows a growing number of vertices
and copies edge bits directly, at a quasipolynomial cost.

## Reproduce

~~~sh
lake build Rule30.ComplexityThirty
python3 -m research.general.complexity.thirty
python3 -m unittest tests.python.general.test_complexity_thirty
~~~

The Python check reconstructs the 59 entries from the raw fields,
compares the packed constants with Lean, and runs a seven-layer
example at instruction boundaries. It does not simulate hundreds of
millions of physical ticks. Full checks of the finite sensor on
ordinary Rule 30 rows are described in the
[scan experiments](../../bobbin/logic_return/Prime.md#nonmonotone-schedules).
