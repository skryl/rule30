# Fixed command and answer sites for bounded two-counter tests

The [five-state station](../overview/README.md) runs a Barrington
program with one physical command pin. Independently of the formula,
table, labels, register values and horizon, bit i appears at site
**−249** at tick **6201i + 533**. A low reading at site **−2** at a
scheduled boundary indicates state zero. The same site on the initial
row selects the requested truth value. The two initial rows differ
only there.

## Autonomous and externally supplied words

For a word of N bits the fixed terminal detector fires at
**6201N + 6566** exactly on an accepting outcome, with no matches at
any other tick. The eastern exterior is blank and the western one
has period 101. Patch geometry is independent of every bit value.

The names below are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent`.

* `Word.drive` permits one substitution at each command pin. All
  other cells retain their actual Rule 30 values. `Word.substitute`
  proves the full detector law for every replacement word of the same
  length. `Word.autonomous` identifies the unaltered trajectory when
  the programmed values are retained.
* `Circuit.pulse` compiles any Boolean formula. The target cycle sends
  logical state 3 to 0. Thus initial station state 4 requests true,
  and state 0 requests false. The program uses at most 10·4^depth
  commands, with a sharper bound using the number of nested binary
  gates. `Circuit.pin` identifies each constant or input literal.
* `Flow` accepts a growing series of five-cycle tests. Its six fixed
  initial commands 000101 map logical states 0 and 3 to 0 and 4,
  respectively, so it can use the existing first-HALT scripts. The
  double high at every stage is an identity marker.

## Two-counter applications

`Machine` fixes the label count and entry. `Machine.pulse` reports
whether a table halts by H, or its complement. The script includes
only literal queries about instructions and thresholds on the two
inputs. The number of commands is at most
6 + `Two.Reach.First.Machine.budget m H`, quadratic in H at fixed
label count m + 1. The horizon and shape are fixed before the actual
instruction and operand bits are supplied.

`Universal` uses one sequence of literal positions for **all** finite
two-counter tables, entry labels and operands. Stage d covers source
steps i with `First.Global.release m i ≤ d + 1` and uses at most
6 + (d + 1)² + 2(d + 1) commands through that stage. At the prescribed
ticks the reading at −2 eventually stays low exactly when the machine
halts. `Universal.stable` proves this for a single autonomous infinite
row per instance. That row can depend on the instance arbitrarily far
west, so this result still lacks a finite-input universality encoding.

For each finite stage, `Universal.pulse` gives an autonomous detector
with a fixed exterior. In the separate intervention experiment
`Universal.on_pin` uses one common starting row for each request and
stage, with the instance supplied at the pin. Neither experiment
needs a precomputed answer.

## Replay

```python
from research.double_tape_pent.circuit.double_tape_pent_circuit import formula, replay

low = formula(("atom", "x"), lambda _: False)
high = formula(("atom", "x"), lambda _: True)
assert not replay(low).hit
assert replay(low, override=high).hit
```

The Python replay reads the programmed pin before each optional flip,
the station after every loop, and all detector sites at the final date.
The Lean proof gives the all-tick exclusion. `install(...).hits()` also
supports a finite physical scan using the full stationary report.

```sh
lake build Rule30.DoubleTapePentMachine Rule30.DoubleTapePentUniversal
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent_circuit.py -v
```
