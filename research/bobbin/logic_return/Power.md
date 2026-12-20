# One ratio that could exclude every fixed-cost unary countdown

Take the single high residue 0 in the [five-rule source](../../forward_loom_bobbin/fifo/README.md).
For each depth n, consider all 5ⁿ possible sequences of entering
write phases. Count two things.

* S(n) counts histories on which one copy of 0 still has a productive
  descendant after n sweeps.
* V(n) counts histories on which **some** number of copies of 0 does.
  Each history may use a different number of copies.

A descendant is productive if it is a digit other than 3, hence emits
at least one high on the next sweep. These are mathematical tests on
a segment, with no assumption that an autonomous run visits all these
histories.

Suppose the states L Uᵐ R at a fixed cursor can decrement m by one
in a fixed number of sweeps, returning to a phase-equivalent state
at every positive m. Let M be the number of highs emitted by LR
on its first sweep. Then for every n and every productive unit U,

    V(n) ≤ M · S(n).

[Lean checks this bound](../../../Rule30/BobbinLogicReturnPowerRatio.lean).
Proving that the ratio V(n) / S(n) is unbounded would rule out this
form of decrement in full. The asymptotic question remains open.
The [base-five register](CM2.md) instead divides a repetition count
by five. The bound does not rule out that approach or settle the
power of the original Bobbin machine.

## Finite counts

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_power --depth 10
python -m unittest tests.python.bobbin.test_bobbin_logic_return_power
lake build Rule30.BobbinLogicReturnPowerLoss
```

| Depth n | Histories | V(n) | S(n) | V(n) / S(n) |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1.000 |
| 2 | 25 | 17 | 17 | 1.000 |
| 4 | 625 | 353 | 337 | 1.047 |
| 6 | 15,625 | 8,177 | 7,047 | 1.160 |
| 8 | 390,625 | 198,593 | 151,779 | 1.308 |
| 10 | 9,765,625 | 4,912,337 | 3,334,085 | 1.473 |

These are [executable counts](bobbin_logic_return_power.py).
The ratio increases in this table. Extrapolating this trend would
not give a proof.

## Why it suffices to count powers of just one digit

On a length-n history, 5ⁿ copies of any word restore the entering
phases. Adding another such group just duplicates the descendants.
A surviving shorter prefix also contributes to every longer word.
Thus [5ⁿ copies suffice](../../../Rule30/BobbinLogicReturnPower.lean)
to test survival under arbitrary repetitions at depth n.

After the first sweep, five copies of U restore the first phase.
Use each of the five resulting words as a new unit for the remaining
n−1 sweeps. Either every such child is productive, or some entering
phase makes a word entirely of 3s. In that case every other phase
gives a constant run, since changing the phase translates every
residue equally. Taking a positive power of a unit preserves its
power support. Thus the five counts are the counts for single
digits, in a different order.

This proves by induction that [no productive unit has smaller power
support than 0](../../../Rule30/BobbinLogicReturnPowerMinimum.lean).
If the first cursor moves, the children of five copies are cyclic
rotations of each other. [Their counts coincide](../../../Rule30/BobbinLogicReturnPowerRotate.lean),
which speeds up the computation.

## Why the flanks impose an upper bound

The [inverse-power argument](Countdown.md) says that if a history
clears LR, the phase history at the cut after L must clear every
power of U. The action of L permutes the histories of the given
depth. Consequently the [number of surviving histories for LR](../../../Rule30/BobbinLogicReturnPowerBarrier.lean)
is at least V(n).

Each emitted high in LR contributes at most S(n) histories. For
one high the five possible first phases simply translate its
residue through the five digits. Earlier highs can permute the
later phase histories, preserving the count. Summing over all M
highs gives the claimed upper bound.

## Why the power fraction can look close to one half

The exact recurrence is V(n+1) = 3V(n) + V₄(n), with V₄ defined
using powers of 4. Treating V₄(n) as 5ⁿ gives the upper bound
2V(n) ≤ 5ⁿ + 3ⁿ. The finite counts above attain it.
However, the following history restores every phase of five copies
of 4 and leaves a single 3.

    3422000122024441114444332430334

No number of copies of 4 survives this history. Hence the upper
bound is [strict from depth 32 onward](../../../Rule30/BobbinLogicReturnPowerLoss.lean).
The apparent pattern at small depths cannot be used as an identity.
