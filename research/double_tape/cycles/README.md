# Changing memory below recurring commands

The [return theorem](../repeat/README.md) restores both command
regions on one trajectory. The lower growing marker prevents the whole
row from returning. Four further modules describe the resulting
memory, a conditional digit transfer, and its downstream effects.

## An unbounded register on the same row

Let `T` be the proved command return bound and fix any observation
phase `u`, including one of the zero-report times. In the moving
frame let `r[k]` be the rightmost difference from the initial row
after `T · 2^k` ticks. The upper region has returned and the left
marker has moved. Consequently that difference exists, lies below
the restored region, and is found in an explicit finite interval.

[Theorem cycles](../../../Rule30/DoubleTapeCycles.lean) gives one sequence of
these rays. At `u + Tm` the control region reproduces its state at u.
Meanwhile the first n carry digits recover `m mod 2^n` for **every**
n. The decoder uses the original trajectory at phase u. There is no
upper bound on the number of distinguishable sweeps.

## Conditional action and a causal comparison

At scale `D = T · 2^i`, write P and Q for the raw cells on
`r[i]` and `r[i+1]`, measured every D ticks starting at u.
Theorem `carry` proves

```
P_next = !P
Q_next = Q XOR (P XOR bias)
```

The polarity `bias` is fixed by the chosen pair and phase. Thus Q
changes on one value of P and holds on the other. The proof uses
the complement of P after D and the complement of Q after 2D. The
relation holds autonomously on all checkpoints.

Theorem `controlled` also tests causation. Take the finite input
band strictly above Q through P from either of two reachable phases.
Keep every other site common and set Q to an arbitrary bit. Both Q
values obey the same conditional rule. The band can contain intervening
cells in addition to P.

[Theorem downstream](../../../Rule30/DoubleTapeDownstream.lean) reaches any
later named digit `i+d`, for `d > 0`. The second input uses an odd
phase shift m less than `2^(d+1)`, in units of D. A finite band is
copied from that phase. The only changed named tap is i. Every site
at and below the target starts unchanged. The target still differs
at common elapsed times

```
D · (m·a + 2^d·l),    0 < a < 2^d,    l = 0, 1, 2, …
```

The two observed target traces also occur on the unedited orbit.
The finite-band copy isolates the effect from the lower sites.

## From reports to fresh storage

[Theorem fire](../../../Rule30/DoubleTapeFire.lean) compares the positive and
zero report phases of B initially equal to one. These are actual
ticks 1871 and 3891 of a single run. The phases disagree on the
report bit and may also disagree on other cells of a finite band.
Every site below `leftCell(a) − 7782` initially agrees. Every
sufficiently deep carry tap later distinguishes the phases at
a common elapsed delay, and again every half-period of that tap.
This comparison isolates a finite region, without attributing the
entire difference to the report bit alone.

[Theorem trigger](../../../Rule30/DoubleTapeTrigger.lean) gives a separate
single-cell experiment. On the period-101 stock, clear site
`200 + 1818b` and leave every other cell alone. A detector at
moving ray 200 reads positive up to checkpoint b and zero there.
A local update copies the test to ray 198 on the next tick.
At the zero all rays strictly below 200 still agree with stock.
For each sufficiently deep carry digit k, its cell differs from
the unedited stock at the odd multiples of `2020 · 2^k` after that
zero and agrees at the even multiples. When b is zero this holds
for all k. Theorem `finiteTrigger` allows an ordinary later marker
instead of stock as the control for any specified finite horizon.

The large command period T is a mathematical bound. The practical
replay uses the same general carry theorems on the much smaller
single-marker period of 2020. It finds the first four rays
`196, 193, 192, 189` for `b = 0`. For source 0 and target 3 the
two reachable input bands differ only at 196. Ray 189 distinguishes
them after 18 periods and then at intervals of eight periods.

```sh
lake build Rule30.DoubleTapeTrigger
python3 -B -m unittest discover -s tests -p 'test_double_tape*.py' -v
python3 -m research double_tape_cycles 0 3
python3 -m research double_tape_cycles 1 2 --phase 1871
```

A carry transfer has a fixed polarity and cadence. The recurring
commands reload their original inputs. Choosing subsequent machine
instructions from the new memory and routing them back to the
counter heads remain open.
