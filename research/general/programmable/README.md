# Repeating logic gates in a 48-cell patch

[Run the pair of gates](https://rule30.computer/#circuits?demo=programs&mode=paired&word=88&state=24)

Set five cells individually and choose one 43-cell program. On blank tails, **the entire program returns every 2,048 ticks**, next to its updated register. Each round starts 2,048 sites to the right of the previous one. The same circuit can execute indefinitely.

[Programmable.lean](../../../Rule30/Programmable.lean) checks two program families. Both store the register at sites 0 through 4 in physical order `Z D C B A`, followed by the program at sites 5 through 47. The three controls A, B, C return unchanged. The initial D and Z can be either bit. Everything to the left of Z can be arbitrary.

| Program | Update of D | Update of Z | Number of choices |
| --- | --- | --- | --- |
| Single gate | D | Z XOR p(A,B,C) | 256 |
| Paired gates | D XOR g(A,B) | Z XOR h(B,D) | 16 × 16 |

All the right-hand sides use the values at the start of the round. The paired program's second gate therefore **reads a value computed by the first gate one round earlier**. In particular, after two rounds,

$$Z_2=Z_0\oplus h(B,D_0)\oplus h(B,D_0\oplus g(A,B)).$$

## Run it

```sh
python3 -m research programmable 88 11000
python3 -m research programmable --single e8 11100
python3 -m research programmable --check
```

The five input digits on the command line are ABCDZ. A single gate uses bit $A+2B+4C$ of its hexadecimal opcode, so `e8` gives majority. Paired mode uses the high nibble for g and the low nibble for h. The bit addresses in each nibble are $A+2B$ and $B+2D$ respectively. In `88`, both gates compute AND. Here is the run with A and B high.

| Tick | D | Z |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 2,048 | 1 | 0 |
| 4,096 | 0 | 1 |
| 6,144 | 1 | 1 |
| 8,192 | 0 | 0 |

At tick $t$, Z is read at $t$ and D at $t+1$. If A is low instead, neither bit changes from zero at the checkpoints. Opcode `fc` counts through all four phases regardless of A, B and C.

## Find and check the programs

Measure site $i$ at physical position $t+i$ after $t$ steps. Its next value is its current value XOR the OR of the next two cells. Thus the program evolves independently of the register. When a period-$p$ program has one more cell added at its left end, that cell either returns after $p$ ticks for both starting values or flips for both. In the first case the extensions are two different cycles. In the second case they are two phases of one cycle of length $2p$.

[The search](../../../native/programmable_search.cpp) starts with a single 1 and tracks one representative of each cycle. It discards periods greater than 2,048. A batch computes the action on all 16 choices of A,B,C,D in parallel. The two values of Z differ by XOR with 1 throughout. Squaring the 5-bit action gives the return after exactly 2,048 ticks. Shifting the start of a cycle by one tick conjugates this return by the one-tick action. This gives every other phase without repeating the whole calculation.

```sh
make programmable_search
./programmable_search >programs.txt
python3 -m research programmable --programs programs.txt
lake build Rule30.Programmable
```

Each output row is the mode, the opcode and the program as a decimal integer with site 5 in the low bit. The program is zero-padded to 43 bits. The search uses AVX-512, AVX2 or a scalar lane according to the compilation target. The proof uses only the final constants and the physical Rule 30 recurrence. The Python replay independently checks all 16,384 combinations of mode, opcode and initial register bits.

| Lean theorem | Guarantee |
| --- | --- |
| `prepared`, `finite` | A seed supported on the 48 specified sites |
| `verified`, `Placed.once` | Kernel-checked update of the complete strip |
| `Placed.forever` | An arbitrary number of rounds in one orbit |
| `code_ok`, `pair_ok`, `paired` | The Boolean functions and the second use of D |
| `four`, `counter` | Four rounds always restore the register, and all four phases can be distinct |

The programs run repeatedly with the same truth tables and read-only inputs. The two writable bits have a four-round bound. This gives a small reusable circuit, leaving an unbounded writable tape and a stationary halting detector open.
