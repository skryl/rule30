# Two traveling registers

At tick zero choose the values at sites **175** and **177**.
Every other cell can stay fixed. Run ordinary Rule 30 for 687 ticks.
The two chosen values now occupy sites **0** and **34**.

The next operation uses both registers. It writes their NAND into
the new X and moves the old X into the new Y. At the following gate
the old X participates again, this time as the second operand.

## Follow the inputs

```sh
python -m research front_pair NNNNNN --bits 11
python -m research front_pair NNNNNN --bits 10
python -m research front_pair TNNNTT --bits 01
python -m research front_pair --check
```

The first two rows differ only at site 177. Each entry in the table
is a pair of literal cells in the indicated run.

| Tick | X site | Y site | Input 11 | Input 10 |
| ---: | ---: | ---: | :---: | :---: |
| 687 | 0 | 34 | 11 | 10 |
| 2,247 | −403 | −369 | 01 | 11 |
| 3,807 | −806 | −772 | 10 | 01 |
| 5,367 | −1,209 | −1,175 | 11 | 10 |

Write `Xₙ` for the bit at `−403n` at tick `687 + 1560n`.
The bit 34 sites to its right is `Yₙ`. On the same infinite orbit,
for every natural number `n`,

```
Xₙ₊₁ = NAND(Xₙ,Yₙ)
Yₙ₊₁ = Xₙ
```

In particular, starting at the second gate each NAND takes two
successive values of X. Both reach the gate in the row itself.

## Choose the operations

Any sequence of the following commands works. A control cell
29 sites left of X distinguishes the two commands.

| Command | Control | Ticks | Move left | New X | New Y |
| --- | ---: | ---: | ---: | --- | --- |
| N | 0 | 1,560 | 403 | NAND(X,Y) | X |
| T | 1 | 195 | 48 | X | NOT Y |

Using one of each in either order gives a fixed 1,755-tick clock.
Every 451 sites the order bit `c` changes the signs of the operands.
For `NT` the next pair is `(NAND(X,Y), NOT X)`.
For `TN` the next pair is `((X implies Y), X)`.
All commands are placed before tick zero. The simulator only reads.

## What is verified

Import [PairComputer.lean](../../../Rule30/PairComputer.lean) and open
`Rule30.Rotor.Front.Pair.Launch`.

- [PairStart](../../../Rule30/PairStart.lean) proves `inputs`, `independent`
  and `activate`. The two starting cells vary independently and
  no other site changes in the initial row.
- [PairComputer](../../../Rule30/PairComputer.lean) proves `entered`,
  `orbit`, `feedback` and `controlled` at every operation.
  For an ultimately periodic program, `common` gives the same
  eventual periodic left background for all four input assignments
  and a blank right background. The left period can depend on
  the chosen program.
- For any finite number `N` of consecutive NAND shifts, `patch`
  and `replay` give a seed supported within
  `[−688 − 1963N, 762]` on two blank backgrounds. Its paired
  samples are correct through the requested number of shifts.
- [PairCheck](../../../Rule30/PairCheck.lean) verifies finite sets of possible
  right continuations. The moving signal has two phases and two
  positions 19 sites apart. The raw bits at the two register sites
  distinguish all four possibilities. Every command returns to this
  encoding. The same two boundary columns for every input make it
  possible to prepare all later commands independently of the data.

The two registers retain only a finite state. The repeated NAND
alone enters a three-state cycle. A universal simulation still
needs an unbounded writable store under control of the computation.

To reproduce the finite guard certificates from the 19-cell ground
word, run `python -m research front_pair_certificate`. The script compares the
nine generated modules byte for byte and checks the launch word.
The kernel verifies the transitions independently of the generator.
