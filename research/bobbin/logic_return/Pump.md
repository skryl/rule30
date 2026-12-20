# Beyond finite Boolean combinations of context-free languages

Can a finite set of context-free grammars predict whether Bobbin's
binary queue will ever empty? **No, even if an arbitrary truth table
combines their answers.** Lean checks this for both exhaustion and
survival on the [fixed five-appendant source](../../../Rule30/ForwardLoomBobbin.lean).

The machine consumes one bit and advances through
`10000, 00100, 01000, 0, 00110` cyclically. A consumed one appends the
current word. A consumed zero appends nothing. The theorem concerns the
set of finite binary inputs on which this process ever reaches an empty
queue. It uses ordinary runs from the first command with no later edits.

The result rules out, for example, any finite panel of independent
pushdown automata followed by a truth table. It leaves open whether an
algorithm with more memory could decide exhaustion. It also leaves
open the construction of a universal machine and any question about
detecting a halt on a physical Rule 30 orbit.

## An experiment with one fixed suffix

Use the same 35-bit block B throughout.

```text
10000 10000 01000 00010 00100 00100 00010
```

The one in each group of five is at position 0, 0, 1, 3, 2, 2 or 3
respectively, counting from zero. Put N copies of B in front of one
[compiled suffix](../../../Rule30/BobbinLogicTailTrioEnd.lean).
The suffix starts the [Strip mode](Valuation.md) with a budget of
d+1 calls. Each call depends on the current number of blocks.

| Current count | Next action |
| --- | --- |
| 5x + 3 | Replace the count by x + 3 and continue |
| 5x + 4 | Erase the data and exhaust the queue |
| 5x + 1 | Erase the data and leave a high bit that persists forever |

Only these three cases are needed. For d = 1, N = 8 changes to 4 and
exhausts. N = 11 stays live after one call. A second suffix exchanges
the two terminal answers, so 8 stays live and 11 exhausts.

| Suffix | Blocks | Initial bits | Complete sweeps to the terminal high-bit state | Result |
| --- | ---: | ---: | ---: | --- |
| Ordinary | 8 | 209,190,384,160,285 | 196 | Exhausts |
| Ordinary | 11 | 209,190,384,160,390 | 98 | Survives |
| Swapped | 8 | 209,192,233,094,685 | 196 | Survives |
| Swapped | 11 | 209,192,233,094,790 | 98 | Exhausts |

The compressed binary replay also executes a final sweep to consume
any residual zeros. The [terminal proof](../../../Rule30/BobbinLogicTailTrioEnd.lean)
establishes the permanent result on the surviving runs.

## How to defeat any proposed period

For each d, one fixed suffix works for arbitrarily large n.
Start with

```text
N = 5^d (5n + 1) + 3.
```

The count drops d times, reaching 5n + 4. Now propose any positive
period e smaller than 5^d. Write e = 5^t u, where 5 does not divide u.
Then t < d. Choose k among 1, 2, 3, 4 so that ku has remainder 3
modulo 5. Starting at N + ke, the first t calls drop the count and
the next count is

```text
5^(d-t) (5n + 1) + 3 + ku.
```

Its remainder is 1, so this run takes the opposite exit. For example,
at d = 1 and n = 0 the proposed periods 1, 2, 3 and 4 all fail.

| Period e | Copies k | First N | Opposite N + ke |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 8 | 11 |
| 2 | 4 | 8 | 16 |
| 3 | 1 | 8 | 11 |
| 4 | 2 | 8 | 16 |

[Pump.yes and Pump.no](../../../Rule30/BobbinLogicReturnPumpSource.lean)
prove both computations. [Pump.raw and Pump.decision](../../../Rule30/BobbinLogicReturnPumpResult.lean)
connect these calculations to the unmodified binary input and both
terminal choices. The suffix depends on d and the chosen polarity.
It never depends on n, e or k. A single suffix for all d would be a
stronger and presently unproved form of reuse.

## Why every finite panel has a period

Fix B above. Every context-free language L admits a positive period p
that works for **all** suffixes z. For each fixed z, once N is large
enough, membership of B^N z in L agrees with membership of B^(N+p) z.
The threshold can depend on z. The period cannot.

The distinction matters because merely proving eventual periodicity
separately for each suffix would allow the period to grow with d.

1. [Normalize any finite grammar](../../../Rule30/BobbinLogicReturnPumpCFG.lean)
   on nonempty words. This step permits empty productions, unit rules
   and arbitrary strings on the right-hand sides of the original rules.
2. [Label parse nodes](../../../Rule30/BobbinLogicReturnPumpGrammar.lean)
   by nonterminal, starting position modulo 35 and span of the repeating
   part modulo 35. There are c = 1,225q labels for q nonterminals.
   Nested nodes with identical labels and the same suffix allow the
   intervening context to repeat, adding whole blocks each time.
3. [Bound pure subtrees](../../../Rule30/BobbinLogicReturnPumpPath.lean).
   If no such short repetition exists, a subtree inside the prefix
   spans at most L = 2^c bits. Otherwise descend to a subtree with
   between L+1 and 2L bits, then follow the larger child for c edges.
   Among these c+1 nested nodes a label repeats.
4. [Follow the boundary](../../../Rule30/BobbinLogicReturnPumpSplit.lean)
   between prefix and suffix. Each step either drops some suffix,
   allowing induction on its length, or discards a pure sibling
   spanning at most L bits. At most c consecutive steps can keep the
   suffix unchanged without a repeat. The resulting
   [bound](../../../Rule30/BobbinLogicReturnPumpBound.lean) says any
   accepted prefix longer than L + |z|cL bits permits adding arbitrary
   multiples of e blocks for some 1 ≤ e ≤ (2+c)L.
5. [Choose p = ((2+c)L)!](../../../Rule30/BobbinLogicReturnPumpPeriod.lean).
   Every possible e divides p. Hence, after the threshold, membership
   propagates forward by p. On each residue class it eventually remains
   constant. Taking the largest of the finitely many waiting times gives
   the claimed equivalence.
6. [Combine periods](../../../Rule30/BobbinLogicReturnPumpBoolean.lean)
   by multiplication. Once all component answers agree after a shift,
   any truth table of those answers agrees as well.

Take d large enough that 5^d exceeds the proposed common period. Fix
the corresponding suffix and then choose n beyond its threshold.
The two block counts above contradict the common period. This proves
`Pump.beyond` for the entire source language, without restrictions on
how a putative panel classifies inputs outside the examples.

## Reproduce

From the repository root, run the Lean proof, the short tests, and
both binary demonstrations.

```sh
lake build Rule30.BobbinLogicReturnPumpBoolean
python -m unittest tests.python.bobbin.test_bobbin_logic_return_pump
python -m research.bobbin.logic_return.bobbin_logic_return_pump --binary
python -m research.bobbin.logic_return.bobbin_logic_return_pump --binary --swap
```

For larger witnesses, omit `--binary` to run just the arithmetic.
The compiled binary suffix grows quickly with depth.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_pump --depth 8 --n 100 --period 625
```
