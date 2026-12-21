# A two-label target for deterministic logspace

**Conditional result.** One particular extra operation would let a
five-state Rule 30 processor simulate arbitrary networks of adjacent
switches. Routing in those networks is complete for deterministic
logarithmic space (L). The operation still needs to be found in
Rule 30, with an efficient initial encoding. This does not establish
L-hardness for ordinary Rule 30 prediction.

A separate [unconditional construction](SWITCHES.md) implements any
finite list of optional swaps using positive pins with quasipolynomial
cost. The question here is how to achieve polynomial cost.

## What is already physical?

The [weighted processor](../../bobbin/logic_return/Prime.md) holds a
label a in 0 through 4 and a nonnegative counter k. It starts at (2,0).
The following commands already have physical proofs.

| Command | Action |
| --- | --- |
| 0 or 1 | [Permute the label](POSITIVE.md) without changing k |
| +j | Add one if the label is j |
| −j | Subtract one if the label is j, legal only if the new count is nonnegative |
| ? | Expose k > 0 as a single raw cell and continue with the same state |

The [board theorem](../../../Rule30/BobbinLogicTailPrimeWeightBoard.lean)
proves that ? has a fixed time and position on a finite program.
The [readout](../../../Rule30/BobbinLogicTailPrimeWeightProbe.lean)
is nondestructive. There is no step in this instruction list that
uses the result of ? to select the next label.

## The missing operation

For a supplied bound B, implement the following action at a common
duration and displacement for all k from 0 through B.

| Incoming label | k = 0 | k positive |
| --- | --- | --- |
| 0 | 2 | 0 |
| 2 | 0 | 2 |

Keep k unchanged and expose the whole prepared continuation. No other
input labels are needed. We call this hypothetical command REFLECT.
[Mirror](../../../Rule30/ComplexityReflect.lean) states the full interface
as a hypothesis. In particular the raw input field must work on every
allowed state. There is no axiom asserting that such a device exists.

## How to visit any position

Interpret (0,k) as the nonnegative integer k and (2,k) as −k−1.
The three instructions **+2, REFLECT, −0** move this signed pointer
down one. On positive positions the count decreases. At zero the
reflection sends it to −1 without underflow. On negative positions
the count increases. **+0, REFLECT, −2** moves up one.

REFLECT exchanges positions −1 and 0. To exchange positions j and
j+1, move down j+1 steps, apply the exchange and undo those steps.
Every other position returns unchanged. To enable the exchange by
one input bit b, use the following sequence at the boundary.

1. Temporarily add b to k on either live label.
2. Reflect. If b is high both labels are away from zero.
3. Subtract b from the count, then reflect again.

When b is low the two reflections cancel. When b is high the last
one acts alone. The temporary arithmetic requires no new instruction.
The five commands `0b000` swap labels 2 and 4 when b is one, and do
nothing otherwise. Use this permutation before and after +4 to change
the count only for label 2 with b high. The fixed word `010101`
swaps labels 0 and 2. Conjugate by that word to handle label 0 too.
The same argument works for −4. No reflection ever sees label 4.

[Lean checks](../../../Rule30/ComplexitySwitch.lean) the actions and
absence of underflow. Each [adjacent switch](../../../Rule30/ComplexityNetwork.lean)
at j costs 76+6j abstract commands, including the bit control.
Three initial commands move from −1 to 0. For s switches of indices
less than n, let B = 3+s(76+6n). The count cannot exceed B.

## Why this would matter for complexity

The routing question starts at position zero and asks whether the
final position is positive. With a unary number of positions it is in
L. Scan the switches while storing one position. The following reduction
from [ORD](https://doi.org/10.1006/jcss.1997.1485) gives hardness under
nonuniform AC⁰ reductions. In ORD, two designated vertices s and t
lie on a directed line. Decide whether s appears before t.

* Close the line into a cycle by adding a dummy vertex 0 before the
  head and after the tail. Track a three-valued flag, initially 0.
  At s exchange flag values 0 and 1. At t exchange 1 and 2. Then
  follow the successor. This step on vertex-flag pairs is a permutation.
* Start at the dummy vertex with flag 0. After one full cycle the
  vertex is again 0. The flag is 2 if s occurred first, 1 otherwise.
  Use position 3v+flag, then exchange positions 0 and 1. The final
  position is positive exactly on yes instances.
* To realize a permutation π of m points, reserve a second bank of m
  points. For each i,j, exchange positions i and m+j if π(i)=j.
  Enabled exchanges are disjoint. Exchange the banks unconditionally.
  An input in the first bank now sits at π(i) in that bank.
* Realize each distant exchange by adjacent exchanges from the left
  endpoint to the right, then back, omitting the last edge on the
  reverse pass. Use the same enable bit throughout. The whole schedule
  depends only on size. Each bit tests an input edge, a missing
  predecessor or successor, or a designated vertex. These are
  constant-depth tests with unbounded fan-in. The schedule is polynomial.

The [conditional orbit theorem](../../../Rule30/ComplexityMirror.lean)
proves a raw answer by B(9,144 + T) + 192 ticks, given a mirror of
duration T for that bound. It also clips the word to its light cone.
To transfer the lower bound we must still construct the device with
polynomial cost **and show that the resulting physical input can be
generated by a sufficiently weak reduction**. For example, an AC⁰
layout would suffice. A computationally expensive inverse setup could
hide the very routing problem being reduced.

## Test the specification

```sh
python -m research.general.complexity.switch 0,1 1,1 2,0
python -m unittest tests.python.general.test_complexity_switch
lake build Rule30.ComplexityMirror
```

The [abstract interpreter](switch.py) explicitly supplies the missing
step. Tests check signed motion, permutations through five positions
and each pair of marked vertices on every three-vertex line. The
physical pieces can be exercised separately with the weighted replay.

```sh
make orbit_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_weight '? +2 ? 0 -4 ?'
```
