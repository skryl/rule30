# Two coupled writable registers in 42 cells

One Rule 30 row executes a 12-bit instruction over and over on two
two-bit registers X and Y. All four data bits are individual cells.
Every 1,024 ticks the program and its two spacer cells return exactly,
next to the **new** X and Y. The result of a conditional update can
control the carry on a later update.

The program supports **4,096 instructions**. Each is a table of four
operations on Y, addressed by the current X. X counts down modulo 4.
An operation can preserve Y, increment it, decrement it, or choose
another of the eight available permutations. Everything is loaded at
tick zero on blank tails.

## Replay

```sh
make orbit_fast
python3 -m research coupled 011 2 2 --rounds 10
python3 -m research coupled 415 0 0 --rounds 8
python3 -m research coupled --compare --rounds 4
python3 -m research coupled --check
```

Instruction `011` decrements Y only if X is zero. Instruction `101`
increments on the same test. Instruction `415` decrements Y if X is
zero, increments Y if X is 2, and holds it otherwise. All arithmetic
is modulo 4.

| Tick | X | Y | Action on the next round of `415` |
| ---: | ---: | ---: | --- |
| 0 | 0 | 0 | Decrement |
| 1,024 | 3 | 3 | Hold |
| 2,048 | 2 | 3 | Increment |
| 3,072 | 1 | 0 | Hold |
| 4,096 | 0 | 0 | Decrement |

At tick 1,024 in a separate copy, flip only the newly written low
bit of Y. That changes Y from 3 to 2. At tick 2,048 the high bit is
still 1 in both copies. The increment then gives 0 and 3 respectively.
The **high bit differs** because only one addition carried. This same
experiment succeeds at every tick 3,072 + 4,096k with no further edits.

## Program format

Write X = A + 2B and Y = D + 2Z. Bits 0 through 3 of the opcode give a
Boolean function g(X). Bits 4 through 11 give h(X,D), indexed by X+4D
within that group. The simultaneous update is

```
X' = X − 1 mod 4
D' = D XOR g(X)
Z' = Z XOR h(X,D)
```

The physical layout in increasing order is Z, spacer E, D, spacer C,
B, A and 36 program sites. At round n the window starts at 1,024n.
Every cell on its right is zero. The left exterior is unrestricted.

[CoupledCPU.lean](../../../Rule30/CoupledCPU.lean) verifies the complete 42-cell
update for all 65,536 program and initial-data pairs in packed lanes.
[Coupled.lean](../../../Rule30/Coupled.lean) proves the instruction compiler
(`compiled`), exact return for every round (`Placed.forever`), the three
arithmetic examples (`conditional`) and the single-cell test
(`downstream`). The period of the logical state divides 16 rounds.
Y does not change the selection of the instruction on X.

The [search](../../../native/coupled_search.cpp) extends periodic right boundaries one
cell at a time. It computes each four-bit return map with the two
additional spacer inputs, visits its time shifts by conjugation and
retains the first program with the requested response. The output gives
the opcode and the program as decimal integers. The low two program
bits are C and E.

```sh
make coupled_search
./coupled_search >coupled.txt
lake build Rule30.Coupled
python3 -m unittest discover -s tests -p 'test_coupled.py'
```
