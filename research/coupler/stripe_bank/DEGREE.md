# A single tick can depend on the entire lower register

Choose any number n of current control bits and one target. There
is a finite encoding on fixed periodic exteriors. On every fourth
tick, at one fixed phase for this n, a raw cell controls a write to
the target. Its truth table has an odd number of ones. In particular
it has **Boolean degree n** and every control is essential.

The table is a property of a running machine. On *each* prepared row
the register visits every possible assignment, including both old
target values, within **any** consecutive 2^(n+1) samples of this
phase. No one has to change the row between visits. The target
updates on the intervening ticks too.

## What a cell reads

Number the taps of the [growing clock](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md)
from zero. A tap j at time t is at site j−t in this section. The
finite loading fixes the period-28 background through site zero and
blanks everything east of the last tap plus one. The first n+1 taps
can start with any specified bits. Choosing a different lower
assignment can change the preparation between taps.

At the chosen date, let A be the word on taps 0 through n−1,
E the bit at tap n, and j the physical ray number of that tap.
These are **current** bits. The actual cells implement

```text
time t        j−2−t      j−1−t       j−t
               F(A)        0          E
                  \        |         /
time t+1               E XOR F(A)
```

The function F is the same for all those dates. A chosen control
can reverse the answer while E has either prescribed value and
every other lower control agrees. These comparisons can be made
at the very same date across the preparations. They establish
sensitivity at the register level. They do not establish that
only one physical cell in the initial patch differs.

## Why the parity is odd

* The phases for a given lower word are determined recursively.
  For the next bit, keep the phase or add 4 × 2^i ticks. The
  addition preserves every lower bit and complements bit i.
  These two choices enumerate the two halves of a truth table.
* XOR the change of the target over four ticks for every lower
  assignment. Intermediate entries cancel in pairs. The only
  two remaining target samples are 4 × 2^n ticks apart, so they
  are complements. Their XOR is one.
* The same change is the XOR of four consecutive one-step
  changes. At least one of the four tables has odd parity.
  Repeating the cancellation one tick later shows the parity
  repeats every four ticks. The triangular update bijectively
  relabels the lower words, so the result still holds when the
  controls are read at the instant of the write.

In the multilinear polynomial over the two-element field, each
monomial missing a variable contributes an even number of ones.
The product of all variables contributes one. Thus odd parity is
exactly the nonzero coefficient of that product. Lean checks the
parity identity and essential dependence directly.

## A three-bit replay

An independent finite check starts with A, B, E on rays 30, 118 and
214124 respectively. A is the low bit. These are the changes to E
over one tick and four ticks, in order AB = 00, 01, 10, 11.

| Start tick modulo four | One tick | Four ticks |
|---:|:---:|:---:|
| 0 | `0011` | `0001` |
| 1 | `0110` | `1110` |
| 2 | `0101` | `1110` |
| 3 | `0010` | `1110` |

At phase three the immediate control is A AND NOT B. From phase
zero to the next phase zero the three changes are 1, A and A AND B.
That is ordinary binary increment modulo eight. The
[other loading](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankCross.md)
starts its operation at phase one and uses NAND instead of AND.
The numerical taps and the literal three-bit tables are finite
observations. Binary order at every width is not assumed.

## Verification

[Truth tables](../../../Rule30/CouplerStripeBankDegreeFold.lean) ·
[Cancellation](../../../Rule30/CouplerStripeBankDegreeDial.lean) ·
[Four ticks](../../../Rule30/CouplerStripeBankDegreeDelta.lean) ·
[One tick](../../../Rule30/CouplerStripeBankDegreeQuarter.lean) ·
[Permutation](../../../Rule30/CouplerStripeBankDegreeRelabel.lean) ·
[Live controls](../../../Rule30/CouplerStripeBankDegreeCurrent.lean) ·
[Inverse](../../../Rule30/CouplerStripeBankDegreeFree.lean) ·
[Encoding](../../../Rule30/CouplerStripeBankDegreeMachine.lean) ·
[Physical comparison](../../../Rule30/CouplerStripeBankDegreeTable.lean) ·
[Complete sweep](../../../Rule30/CouplerStripeBankDegreeRepeat.lean) ·
[Combined statements](../../../Rule30/CouplerStripeBankDegreeResult.lean)

```sh
lake build Rule30.CouplerStripeBankDegreeResult
make orbit_fast
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_degree
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_degree
```

The [replay](coupler_stripe_bank_degree.py) checks the control,
guard and target cells on all eight rows. The
[tests](../../../tests/python/coupler/test_coupler_stripe_bank_degree.py)
also shrink separate scalar light cones for the three counters.

The selected functions and their order come from the clock.
Arbitrary control values and arbitrarily high degree do not give a
compiler for arbitrary instructions. In particular a fixed width
still cycles. The remaining challenge is to make a current result
select and reuse growing storage.
