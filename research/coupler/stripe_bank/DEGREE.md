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
These three tap positions and tables are now also checked in Lean.
The [original profile](../../../Rule30/GridRevisitMajorityHigherShiftStoreChart.lean)
gives 32 clock rows. The [address proof](../../../Rule30/CouplerStripeBankClockChart.lean)
identifies their registers in this construction. The
[enumeration](../../../Rule30/CouplerStripeBankClockDigits.lean)
checks the one-tick and four-tick equations on every profile row.
The [transfer proof](../../../Rule30/CouplerStripeBankClockTransition.lean)
extends them beyond the transient. The [loading invariant](../../../Rule30/CouplerStripeBankClockLaw.lean)
also gives the same equations from the instant of a valid load of
at least three bits. There is no assumption of ordinary binary
order at greater widths.

## One fixed row, every width

Start with just the period-28 background through zero, and zeros
to its east. This is the same start for all widths. The
[unbounded clock](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md)
generates its own sequence of strictly increasing tap addresses.
On this row and every row with the same background and defect at
site one, the following stronger results hold.

1. At each rank n, once the settling bound for rank n+1 is past,
   every block of 2^(n+1) consecutive samples four ticks apart
   visits each word **exactly once**. The start phase is arbitrary.
2. Over 4k ticks, at any settled phase, the change at tap n is
   determined by the current lower bits. Its truth table has odd
   parity exactly when k is odd. Thus **all** settled ranks perform
   full-degree four-tick operations together. Even k can still give
   a nonconstant operation of smaller degree.
3. Within four ticks each rank has a one-tick operation of full
   degree. At least one common phase serves arbitrarily high ranks,
   by the pigeonhole principle. Once two such ranks have settled,
   their operations at that phase remain simultaneous. This is an
   existence statement about an unbounded set of ranks. It does
   not specify the phase or include every rank in that set.
4. For each selected gate, consider any one control. In every
   complete block there are two samples differing only there among
   the current register bits, with equal old targets and unequal
   answers. The same control comparison works for both old values.

All of this also holds on the continuation of a loaded machine.
Addresses beyond the initialized part can depend on the row. The
observation after aligning the carrier is an exact sample of
the original Rule 30 run.

On the bare start, the native spatial replay at ticks 434000
through 434063 recovered the tables above. Reading every fourth
tick produced 5, 6, 7, 0, 1, 2, 3, 4 and repeated. The replay
checked every stride from four through 32 ticks in steps of four,
at every phase. The numerical start tick is a finite check.

[Temporal parity](../../../Rule30/CouplerStripeBankDegreeWords.lean) ·
[Physical phases](../../../Rule30/CouplerStripeBankDegreePhase.lean) ·
[Unique sweeps](../../../Rule30/CouplerStripeBankDegreeSweep.lean) ·
[Paired visits](../../../Rule30/CouplerStripeBankDegreePair.lean) ·
[Shared phases](../../../Rule30/CouplerStripeBankDegreeCommon.lean) ·
[All strides](../../../Rule30/CouplerStripeBankDegreeNet.lean) ·
[One orbit](../../../Rule30/CouplerStripeBankDegreeTower.lean)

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
also shrink separate scalar light cones for the three register bits.

The selected functions and their order come from the clock.
Arbitrary control values and arbitrarily high degree do not give a
compiler for arbitrary instructions. In particular a fixed width
still cycles. The remaining challenge is to make a current result
select and reuse growing storage.
