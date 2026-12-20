# Unbounded fan-in CNF and DNF on Rule 30

For any list of clauses or terms and any valuation, a **single cell at
site zero** is its Boolean answer on ordinary Rule 30 with blank exteriors.
The time and all the input sites are fixed before choosing the valuation.
Every literal occurrence has one unsigned input cell, including negations.
Multiple uses of one key mean multiple cells initialized with the same bit.

Let L be the total number of literals and C the number of clauses or terms.
The exact resources are

| Quantity | Value |
| --- | --- |
| Tick of output | 33 + 96 L + 120 C |
| Leftmost programmed site | −33 − 96 L − 120 C |
| Rightmost programmed site | 39 + 48 L + 66 C |
| Total programmed interval | 73 + 144 L + 186 C |
| Variable sites | L |

Both empty levels are legal. For example the empty CNF is true and a CNF
with an empty clause is false. No preceding cell readings, finish event,
or postprocessing are required. The formula is fixed in the layout.
Existential or alternating quantification over the input pins is a separate
problem from evaluation of one fixed row.

## Construction

Across an advancing cut, a marker carries a conjunction bit and a preceding
train of 12-tick Q pulses accumulates a nonnegative integer. Define the
effective literal as its value XOR the CNF flag. A term starts with
conjunction true. At each literal take AND with the effective literal.
At each separator add the conjunction to the integer, then reset to true.
Thus the extra integer is the number of failed CNF clauses or successful
DNF terms. The machine also adds known charges to this count.

| Record | Raw width | Added Q pulses |
| --- | ---: | ---: |
| Boot | 72 | 3 |
| Literal | 144 | 8 |
| Separator | 186 | 10 + conjunction |

After discounting the known charges, a single 5-tick local operation
returns the CNF flag XOR the predicate that the extra integer is positive.
This is exactly the requested answer. The result follows at the ray given
by the total width. A translation places that output at site zero.

The input compiler aligns the all-zero template with eight local layers,
which accounts for the eight ticks saved on the prediction time. At a
literal starting at raw ray n, changing its unsigned input changes exactly
one site, at rightmost programmed site minus n minus 17. The polarity
is hardwired after that site. The simulator copies the assignment into
this fixed template, then runs only ordinary Rule 30.

## Check the result

The modules `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrioLogic*.lean`
form the proof. In `Field.Pair.Trio.Logic`, `compute` gives all record
charges, `correct` proves the physical output, `costs` and `finite` bound
the resources, and `literal` states the pointwise input restriction.
`keys`, `unique`, `wire_iff` and `placed` identify the complete ordered
list of unsigned input occurrences.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_logic*.py'
```

The Python API uses lists of lists of `(key, negated)` pairs. For CNF
pass `outer=True`, for DNF pass `outer=False`. Call
`compile_formula(outer, formula)` once and `layout.install(assignment)`
for each dictionary of input bits. `observe` requests only site zero at
the prescribed tick. The independent evaluator is used for regression
checks. These are finite evaluations with known time bounds. The question
of a universal unbounded program with an intrinsic halt signal remains open.
