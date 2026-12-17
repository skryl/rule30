# A traveling chain of NOR gates

Two literal input cells start a NAND. The answer meets another bit
two cells to its left. Rule 30 writes the NOR of the pair at a new
site. This newly written cell serves as the first input of the next
gate. The process can continue indefinitely on one ordinary orbit.

## Try a finite chain

```sh
python -m research front_nor 00101 --nand 11
python -m research front_nor 00101 --nand 01
python -m research front_nor --check
```

Switching from `11` to `01` changes just the initial cell at −17.
The other input is at −20. For `11` the data read by the first command
are both zero, so the next state is one.

| Tick | Site | Current | Two left | OR after 780 ticks | Next state after 1,950 ticks |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,943 | −513 | 0 | 0 | 0 | 1 |
| 3,893 | −1,031 | 1 | 0 | 1 | 0 |
| 5,843 | −1,549 | 0 | 1 | 1 | 0 |
| 7,793 | −2,067 | 0 | 0 | 0 | 1 |
| 9,743 | −2,585 | 1 | 1 | 1 | 0 |

Every entry is sampled from the evolving row. In the moving frame,
packed bit `i` represents site `i − width + t` at tick `t`. The whole
update is `w ^ ((w >> 1) | (w >> 2))`. The preparation code runs
before the first update.

## Exact statement

The namespace is `Rule30.Rotor.Front.Pulse.Launch`.
[PulseComputer.lean](../../../Rule30/PulseComputer.lean) imports all the proofs.

For any payload stream `b`, let `w = computer b x y`. At tick
`t = 1943 + 1950n`, set `p = −513 − 518n` and write `s` for the cell
at `p`. The initial value is `s₀ = NAND(x,y)`.

| Cell | Time | Value |
| --- | --- | --- |
| `p − 2` | `t` | `b n` |
| `p − 211` | `t + 780` | `s OR b n` |
| `p − 518` | `t + 1950` | `NOR(s,b n)` |

- `orbit` and `feedback` prove these equations for every gate.
  `both` also tracks the recurring writes from the original
  [NAND experiment](../traveling_nand/README.md) on the same row.
- `inputs` and `independent` prove that varying the initial pair
  changes only the two specified raw cells.
- `physical` compares two runs whose payload streams differ only
  at index `n`. At tick `t` the entire rows differ only at `p − 2`.
  In particular the rest of the unused program agrees.
- `first` compares `x = 0` and `x = 1` with `y = 1` and every
  payload zero. For each `n`, every earlier tick `u < t` gives
  identical half-lines through site `p − t + u`. At tick `t`
  the two values at `p` differ. This is a first arrival in the
  right-moving coordinates.

## Two background guarantees

For any finite number `N` of gates, `patch` and `replay` prove
that setting the initial row to zero outside
`[−2457 − 2468N, −1]` retains the outputs through gate `N`.
Both exterior backgrounds are fixed blanks. The Python example
uses this finite preparation.

For an infinite, eventually periodic payload stream, `tails`
proves that the right background is blank and the left one is
eventually periodic. The initial pair can vary on these same
backgrounds. The theorem allows the left background to depend
on the payload stream. The proof gives no small period bound.

## How the gates repeat

The traveling signal uses two positions separated by 19 cells.
One bit on its leading edge reports which position is present.
The next 991 sites of prepared material implement an OR in 780
ticks. Two versions of this material differ only in their first
bit. The following 1,477 sites implement NOT in 1,170 ticks.
Each operation restores a permitted signal, including a finite
set of possible trailing words with an unrestricted continuation.

The proof checks all six combinations of command and incoming
value. Two neighboring sites at the far end of the command have
the same timelines for both incoming values up to the last step.
This lets the preparer work from right to left. At each unused
site the initial bit enters its later value by XOR with a known
toggle parity. Thus the program can be prepared before either
input is chosen.

[PulseOrbit.lean](../../../Rule30/PulseOrbit.lean) proves closure for
arbitrary sequences of OR and NOT. [PulseSupply.lean](../../../Rule30/PulseSupply.lean)
constructs the unused material and [PulseCycle.lean](../../../Rule30/PulseCycle.lean)
establishes eventual periodicity. [PulseLaunch.lean](../../../Rule30/PulseLaunch.lean)
joins the first NAND to the chain. To regenerate and compare
the finite transition certificates, run `python -m research front_nor_certificate`.
Lean checks the certificates by kernel reduction.

This machine carries one running bit. The sequence of incoming
operands is prepared in advance. A simulation of a universal
machine still needs a mechanism for reusing growing writable
memory under control of the evolving computation.
