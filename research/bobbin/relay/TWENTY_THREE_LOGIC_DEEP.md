# Depth-three Boolean evaluation on ordinary Rule 30

This extends [CNF and DNF](TWENTY_THREE_LOGIC.md) to AND of DNFs, or
dually OR of CNFs. All three fan-ins are arbitrary, including zero.
The layout has one unsigned bit per literal occurrence and a fixed
program of linear size. Each assignment has exactly one output, at site
zero on a tick chosen by the sizes alone.

For L literals, C innermost terms and G groups, the exact output time
is **69 + 192 L + 72 C + 120 G**. The programmed interval starts at
minus this time and has length **129 + 290 L + 104 C + 186 G**. Both
exteriors are blank. This is a bound in formula size, with repeated
occurrences counted. Sharing a subformula between different parents
means placing a copy for each use.

## What the marker computes

Take the AND of DNFs case first. Each group starts in `live`. These
three states are physical trit markers following a train of Q pulses.

| State | Marker | False literal | True literal | End term |
| --- | --- | --- | --- | --- |
| done | 20020201222 | done | done | done |
| bad | 200212200020 | bad | bad | live |
| live | 202121212 | bad | live | done |

A false literal spoils the current term unless another term already
succeeded. End term promotes a live term into a successful group and
prepares for the next term after failure. The group boundary converts
`live` to one extra Q pulse, adds none for `done`, and starts a fresh
group in `live`. The `bad` state is impossible there because every term
has a separator, including the final term.

Each literal record consumes 290 rays and adds 16 baseline pulses,
each term separator 104 rays and 6 pulses, and each group separator
186 rays and 10 baseline pulses. After subtracting this known baseline
and the entry and exit charges, the extra pulse count equals the number
of failed DNFs. A single physical zero test after the last group
therefore returns their AND. For OR of CNFs the compiler negates all
literal polarities and complements that final cell by its initial value.
Both layouts still take *unsigned* input bits.

This is an exact linear compiler for depth-three formulas with
unbounded fan-in. The pulse train holds the number of failures until
the final sample. The construction alone does not give arbitrary-depth
state reuse or a universal machine.

## Verification and replay

The proof is in `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeep*.lean`.
Use `Field.Pair.Trio.Logic.Deep.correct` for the output, `costs` for
bounds, and `keys`, `unique`, `wire_iff`, `placed` and `literal` for the
input wiring. The 3-state operations are kernel-checked local
certificates in `DeepGate`. The unlimited repetitions and final
translation to ordinary Rule 30 are proved separately.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_deep
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_deep --dual
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_logic*.py'
```

The Python entry point `compile_circuit(outer, f)` takes a list of groups
in the two-level formula format. With `outer=True`, each group is a DNF.
The result supports `layout.install(assignment)` for a dictionary of bits
and `observe(layout, assignment)` for a single physical output sample.
