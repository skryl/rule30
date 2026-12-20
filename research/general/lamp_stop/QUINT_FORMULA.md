# From input bits to a fixed alarm

The 14-site [Quint register](QUINT.md) can evaluate any finite
Boolean formula. Two formulas can also be connected by one bit on
the same Rule 30 orbit. The first one writes a high or low at a
specific site. The second uses that value, and a fixed 193-site
detector reports exactly once if both results are true.

## Try it

Build `orbit_fast` and `hidden_tile_pin` from the repository root.
The simulator accepts bit names, 0, 1, `~`, `&` and `|`.
The names after `--high` are true, and the rest are false.

```sh
python -m research.general.lamp_stop.quint_formula x y --high x y --scan
python -m research.general.lamp_stop.quint_formula x y --high x y --scan --flip
python -m research.general.lamp_stop.quint_formula 'x & ~y' 'z | p' --high x p --scan
```

For the first example the register starts in state 1. The program
is `IIIPPPPQP`. The intermediate cell is site 4904 at tick 90. The
detector occupies sites −194 through −2 for all inputs.

| Run | Intermediate cell | Detector |
| --- | --- | --- |
| Both high | 1 | One hit at tick 32,463 |
| Same row, invert that cell at tick 90 | 0 after the edit | Silent |
| First high, second low | 1 | Silent |

The edit is a diagnostic. Ordinary evaluation uses only the starting
row. The last example uses 44 commands, writes the intermediate bit at
site 16,658 on tick 630, and reports on tick 112,053. The simulator checks
every tick through the tick after the scheduled date when given
`--scan`. Lean establishes the complete infinite-time result.

## How it works

[The compiler](../../../Rule30/LampStopQuintFormula.lean) uses the
six cycles of [the Barrington construction](../../two/barrington/README.md)
with state labels changed to 0, 2, 4, 1, 3. The cycle words, in
chronological order, are as follows.

| Cycle | Forward word | Inverse word |
| --- | --- | --- |
| a | PQP | PPQPP |
| b | PPPPQ | QQPP |
| c | PPQQ | QPPPP |

Each atom issues one of these words or the same number of idle
commands. A negation reverses the requested truth value. A conjunction
uses the two children's words, then the inverse of each, in the same
order. If either child issues only a net identity, the other cancels
itself. The selected pair of cycles leaves the desired cycle when both
are true. A final fixed word handles a negated conjunction.

This compiles with no access to input values. Each nonconstant
instruction then looks at one named bit. The reverse packing of the
whole script into a Rule 30 row may depend on several bits at once.
The instruction count depends on the syntax and can grow exponentially
with the depth of a formula.

* [The first program](../../../Rule30/LampStopQuintFormulaRun.lean)
  asks for the complement using cycle a. Starting in state 1, it
  finishes in state 1 for true or 3 for false. The corresponding raw
  patterns differ only at one site.
* [The second program](../../../Rule30/LampStopQuintFormulaBranch.lean)
  requests cycle b when its own formula is true. It reaches state 0
  precisely when both formulas are true. A final P maps this to 3.
* [The detector proof](../../../Rule30/LampStopQuintFormulaAlarm.lean)
  covers the single-formula and two-formula cases. Replacing just the
  intermediate cell with any value d makes the detector behave exactly
  as if the first formula had returned d.

## Computing power

This gives a compiler for finite Boolean circuits expressed as formulas.
The number of commands sets the only possible report date. A separate
[erase instruction](../../../Rule30/LampStopQuintMergeCards.lean) permits
every map on five states. The [automaton compiler](../../../Rule30/LampStopQuintMergeDFA.lean)
then handles any five-state deterministic automaton reading a finite
word. Neither construction supplies an unbounded work tape or a halt
time determined by an unbounded running computation.
