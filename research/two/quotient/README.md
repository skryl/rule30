# Four arithmetic instructions suffice

[TwoPrime](../../../Rule30/TwoPrime.lean) represents two counters X and Y
by the single positive integer N = 2^X 3^Y. Each original instruction
becomes **one** arithmetic order, with the same program counter.
[TwoPrimeSimulation](../../../Rule30/TwoPrimeSimulation.lean) proves that a
stationary simulation of just these orders would give a stationary
simulation of every two-counter program. The reduction does not
assume such an implementation exists.

| Source | Arithmetic order | Exit |
| --- | --- | --- |
| INC X | N ← 2N | unconditional |
| INC Y | N ← 3N | unconditional |
| DECJZ X | try N ← N/2 | positive exit on exact division, otherwise keep N and take zero exit |
| DECJZ Y | try N ← N/3 | same convention |
| HALT | stop | |

The factors identify X and Y uniquely. No factoring is needed
to execute the orders. `Prime.action` commutes with each step,
`Prime.trajectory` preserves every instruction number, and
`Prime.lift` preserves a hypothetical physical detector including
its silence between events. With these four operations it is enough
to build a reusable device for a single unbounded magnitude and
finite control. A multiplier must be able to grow the magnitude
without a second input or an a priori bound on the number of steps.

## A compiler in the other direction

[Quotient.Order](../../../Rule30/TwoQuotient.lean) allows **any** positive
divisor D and multiplier A. When D divides N it returns A·(N/D)
and takes the yes exit. Otherwise it preserves N and takes the no
exit. This tests divisibility before multiplying, even when A and
D have a common factor. Lean stores D−1 and A−1. Python takes D and
A directly.

The compiler starts with X = N and Y = 0. Every generated instruction
is an ordinary INC, DECJZ or HALT.

1. Drain X and track the remainder in D finite labels. Increment Y
   for every completed group of D. [The scan proof](../../../Rule30/TwoQuotientScan.lean)
   gives Y = floor(N/D) and the exact remainder r.
2. At X zero, choose the success path if r = 0. Otherwise issue r
   increments to X. The finite control now selects A credits per Y
   on success and D on failure.
3. Drain Y, delivering all credits to X. Return to the first label
   of the selected successor. The scratch register is empty again.

For an order returning M, the [exact cost](../../../Rule30/TwoQuotientStep.lean)
is **N + M + 2 floor(N/D) + 2** unit instructions. It includes both
zero exits. Every arithmetic block uses 3 + 2D + A labels. A halt
uses one label. The [assembler](../../../Rule30/TwoAssemble.lean) assigns
numeric addresses to a closed finite list and appends a spare halt.
[The compiler](../../../Rule30/TwoQuotientCompile.lean) proves that every
boundary configuration, the unbounded run and halting agree, including
for programs with failed tests, zero input and cycles.

## Replay

```
lake build Rule30.TwoPrimeSimulation
python -m research two_quotient
python -m unittest discover -s tests -p 'test_two_quotient.py'
```

The supplied program transfers X into Y and removes one unit of Y.
The example starts at (2,1). Its six source steps give seven visits.

| Unit step | Source label | Encoded value | Compiled label |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 12 | 3 |
| 32 | 1 | 6 | 11 |
| 70 | 0 | 18 | 3 |
| 117 | 1 | 9 | 11 |
| 173 | 0 | 27 | 3 |
| 255 | 2 | 27 | 19 |
| 311 | 3 | 9 | 26 |

The failed division by two restores 27 at step 255. The final
division by three leaves 9, representing (0,2). The repository
cross-check compares **all 28 compiled instructions** and each
boundary time, PC and both registers between Lean and Python.

[TwoQuotientRay](../../../Rule30/TwoQuotientRay.lean) connects this exact
table to the [short stored-program encoder](../../two_ray/short/README.md).
Each intermediate unit step has its own physical Rule 30 checkpoint.
The interpreter still uses an external clock and expensive searches.
The example above runs the unit table. Expanding its 28 labels to
the full stored-program orbit would exceed the practical replay range.
