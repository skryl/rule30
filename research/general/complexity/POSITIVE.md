# NC¹ with uncomplemented input bits

**Every NC¹ circuit family reduces to ordinary central-cell prediction
by nonuniform positive projections.** For a particular circuit, every
initial site is 0, 1, or one original input bit. No input complement
is needed, even when the circuit contains negations. Different sites
may carry copies of the same bit. Start once. At a fixed tick a single
ordinary cell gives the result.

The [earlier balanced construction](BALANCED.md) permits copies of
negated inputs. The stronger wiring constraint here holds because one
bit selects the complete action of a physical instruction. This
statement concerns the input map. The predicted function itself can
certainly be nonmonotone.

A [uniform compiler](UNIFORM.md) also handles the uniform version of
NC¹. It uses fixed-size leaf visits to compute any one wire from its
address in logarithmic time.

## How one cell selects a permutation

Start in state 2, with a fixed 36-cell header. Each command uses the
same 9,586-cell field and takes 6,780 ticks for every input state.
The only possible change in field j, indexed from zero in execution
order, is at site −6,591 − 9,586j. That site equals the chosen bit.

| Input bit | Destinations of states 0, 1, 2, 3, 4 |
| --- | --- |
| 0 | 1, 2, 4, 0, 3 |
| 1 | 1, 2, 4, 3, 0 |

After m commands, read the bit at site −23 − 2,806m at tick
12 + 6,780m. It is high exactly when the state is again 2.
[Lean checks the physical encoding](../../../Rule30/BobbinLogicTailPrimeFingerBoard.lean).
Both exteriors can start blank. As usual, centering the light cone
on the answer gives an input of exactly 2t+1 bits for prediction.

## How to implement a negative test

Take a desired five-cycle and track **two** permutations during a
breadth-first search. Initially both are the identity. A 0 or a 1
applies the corresponding transition to both. An X applies the 0
transition to the first and 1 to the second. Reach the pair consisting
of identity and the desired cycle for a positive test. Reverse that
pair for a negative test. This search is only used to discover the
following constant-sized library.

| Cycle | Apply if X is one | Apply if X is zero | Always |
| --- | --- | --- | --- |
| a | `XX0XX` | `001X101X0XX1` | `11011` |
| a inverse | `0X00XX00X0` | `0X1X01XX` | `101` |
| b | `00X0X0X0X0` | `0XX101XX` | `011011` |
| b inverse | `000X00XX0X` | `001X00XX001X` | `100111` |
| c | `000X0X0X0X` | `X0XX101X` | `1110010` |
| c inverse | `0000XX0XX0` | `00X1001X00XX` | `0001001` |

All occurrences of X take the input bit unchanged. These cycles use
the same renaming as the [balanced compiler](BALANCED.md). The
[compiler theorem](../../../Rule30/ComplexityPositive.lean) checks
the strings on all five states for both values. It then proves the
commutator recursion for arbitrary formulas.

For binary depth d the count m satisfies 3m+7 ≤ 43 × 4ᵈ.
Consequently t ≤ 97,180 × 4ᵈ. The [projection theorem](../../../Rule30/ComplexityUnsigned.lean)
returns an explicit function from positions in the 2t+1 bit word to
one of three choices, constant zero, constant one, or variable name.
It quantifies over all assignments after fixing this function and t.
The circuit statement includes sharing, by expanding earlier gates.
Logarithmic depth thus gives polynomial physical length and time.

## Replay

```sh
make orbit_fast
python -m research.general.complexity.positive '~(a&b)' --high a b
python -m research.general.complexity.positive '~(a&b)' --high a
python -m unittest tests.python.general.test_complexity_positive
lake build Rule30.ComplexityUnsigned
```

The NAND example uses 40 commands, 16 input cells and the same read
at site −112,263 and tick 271,212. With both inputs high the result
is zero. With only a high it is one. The tests check the literal
input changes and run all four assignments on the raw automaton.

## Every prefix on one orbit

There is no need to end the physical tape when the script ends. Extend
it west with the default zero-command field repeated forever and keep
the east blank. A finite script changes only finitely many sites on
the pin lattice above. After **every** prefix of length j, including
the empty prefix, the bit at (12+6,780j, −23−2,806j) reports whether
that prefix returns state 2 to itself. The untouched later fields are
outside the light cone of that read. [Lean verifies all prefix
observations](../../../Rule30/ComplexityStream.lean), and
`positive.prefixes("11010", 10)` reads eleven of them on one orbit.
After the finite input, zero commands continue cycling the five states.
This is a moving observation schedule. It does not signal halting.
