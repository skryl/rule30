# An autonomous decrement, a zero test and a downstream write

A single Rule 30 trajectory now does all three. A enters zero and B
decrements. The new B has a zero test whose physical output controls
a later register write. Changing one bit of the initial B changes the
write on a **fixed target**, at the **same future times**. The pulses
and writes are two consecutive digits of an unbounded carry register.

A and B here each hold two bits. A increments on a fixed cycle. An
arbitrary two-counter program still needs a way to operate on two
unbounded magnitudes and to choose its next instruction.

## Fixed-target experiment

Ray j means physical cell `t+j` at tick t. All computations use
ordinary forward Rule 30 on period-101 stock with a finite edit.
One operation takes 16,160 ticks and a block takes 16 operations.
For block m observe the row at

```
t(m) = 16184 + 258560 m
```

Start both rows at A = 3 with S high. Set B to 1 or 3 by changing
only ray 184 at tick zero. The [Lean theorem `contrast`](../../../Rule30/DoubleTapeBranchFixed.lean)
proves the following for every m.

* A enters zero at the first operation of the block. B falls to
  0 or 2, respectively.
* At `t(m)` the two values of ray 182 are opposite. This ray carries
  the post-decrement zero pulse, XORed with the source bit at the
  start of the block.
* Write C for ray 182 and F for ray 180 at that observation phase.
  The next target value is `F(m+1) = F(m) XOR NOT C(m)`. The two
  targets agree on even blocks and differ on odd blocks.

| m | Tick | C for initial B=1 | C for initial B=3 | F for initial B=1 | F for initial B=3 |
|---|-----:|------------------:|------------------:|------------------:|------------------:|
| 0 | 16,184 | 1 | 0 | 0 | 0 |
| 1 | 274,744 | 0 | 1 | 0 | 1 |
| 2 | 533,304 | 1 | 0 | 1 | 1 |
| 3 | 791,864 | 0 | 1 | 1 | 0 |

The source and target are exactly the fifth and sixth carry rays by
`Pair.positions` and `Odd.position`. The theorem `Odd.enable` also
allows either initial target bit and any continuation below it.

## Physical layout and operations

The wider interface extends the [up/down register](../direction/README.md)
with P = 1 and T = NOT Q. Let Q, R, S, U, V be the bits on rays
189, 188, 186, 185, 184 respectively. Set `A = Q + 2R` and
`B = U + 2V`. The packed 17-bit word occupying rays 184 through 200,
lowest ray first, is

```
4 * word(1, Q, R, NOT Q, S) + 2U + V
```

At every operation A increments modulo four. S toggles exactly when
the initial A is 1. The [branch theorem](../../../Rule30/DoubleTapeBranch.lean)
proves the B update for all 32 states and every lower continuation.
All entries are modulo four.

| A before | S low | S high | A after |
|---------:|------:|-------:|--------:|
| 0 | −B | B+1 | 1 |
| 1 | B | B | 2 |
| 2 | B | B+2 | 3 |
| 3 | 2−B | B−1 | 0 |

The three detector samples on ray 187 at offsets 3, 5 and 7 report
`new A = 0`, `old A ≠ 0` and `old A = 1`. On ray 183, the
one-tick sample agrees with the initial bit exactly when B is zero.

Theorem [`Pair.sequence`](../../../Rule30/DoubleTapeBranchSignal.lean) starts
at A = 3, S = 1 and ray 183 high. Every block begins with a decrement,
an increment and a hold on B. Ray 182 at +24 equals its block-start
bit XOR the zero test of the original B. At +16,184 the same ray equals
the same block-start bit XOR the zero test of the decremented B.
The block-start bit itself complements at the next block. These
observations require no resets or external switches.

## Growing storage and proof checks

The A, B and S fields recur after eight operations. The lower marker
at −2 rules out a full return. Theorem
[`cascade`](../../../Rule30/DoubleTapeBranchGrowth.lean) proves that on this
same trajectory, the first five carry rays are 189, 188, 186, 183
and 182. Starting at 182, the first n taps at `t(m)` recover m modulo
`2^n` by the carry-register decoder. The sixth ray receives the
fifth's conditional write with a fixed polarity for each row. The
fixed-target experiment specializes to the rows where both its
position and polarity are shared.

The [strip lemma](../../../Rule30/DoubleTapeStrip.lean) derives the finite
packed evolution from the Rule 30 light cone and the exact stock
return every 101 ticks. The [17-bit](../../../Rule30/DoubleTapeBranchTable.lean),
[19-bit](../../../Rule30/DoubleTapeBranchCarry.lean) and
[21-bit](../../../Rule30/DoubleTapeBranchFixedTable.lean) checks use kernel
reduction. The intermediate words in the last check split the
verification of 258,560 ticks into smaller computations. They are
absent from the input row.

```sh
lake build Rule30.DoubleTapeBranchFixed
python3 -B -m unittest discover -s tests -p 'test_double_tape*.py' -v
python3 -B -m research double_tape_branch --steps 8
python3 -B -m research double_tape_branch --fixed --steps 4
```

The replay computes directly from the input row, using a packed
moving strip. The tests also cross-check the first zero pulse by
evolving the full cone with and without the one-cell change.
