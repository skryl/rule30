# One raw cell per appointment, starting at zero

[Reed.fixed](../../../Rule30/PentaReedUniversal.lean) gives a moving observer
for the [fixed five-rule system](../overview/README.md) that halts by **actual
tape exhaustion**. Each two-counter instance compiles into one finite
patch on two blank tails. One external rule starts at date zero
on every patch. At each live appointment it reads exactly one
ordinary Rule 30 cell and calculates a strictly later appointment.
This includes startup, every head, and every written symbol.

There is no list of reporting commands. A fixed five-state test
reads each visited strobe date in octal, low digit first. It accepts
when the low digit is nonzero and the first 1 it encounters is
immediately followed by another 1. Only visited dates count.

**The clock and its arithmetic are external.** The observer uses
unbounded dates and moving addresses. The five states test one date.
They cannot by themselves follow the trajectory. This gives no fixed
local alarm or new universality claim for Rule 30.

## What happens on the eighth read

The two-appendant table `00,01` on input `10` empties after four
commands. On `01` its entire initial configuration recurs after two.
[Both runs](../../../Rule30/PentaReedMatch.lean) have the same seventh and
eighth appointments. The eighth is a generated symbol on each.
It occurs at **tick 297,545,104,224 and site 297,545,104,185**.

| Input | Current strobe in octal | Raw bit | Next strobe in octal | Accepted |
|---|---|---|---|---|
| 10 | 105216107733 | 0 | 117216117733 | yes |
| 01 | 105216107733 | 1 | 117222137733 | no |

The accepted row ends in digits `117733`, so reading from the low
end finds two consecutive ones. The other low end is `2137733`
and fails at the 2. Both contain `11` elsewhere. No function of
the current date alone can supply the next date on these two jobs.
Their earlier histories differ.

## Why one sample suffices

Use the [Veil startup loader](../veil/README.md) unchanged. Its spare
taps give a unary last-position flag. Each input symbol is already
represented by its own phase bit. The fixed example panel's strobe
is 32 Rule 30 ticks.

After startup, let T be the [Veil time code](../../../Rule30/PentaVeilFace.lean),
m the number of low digits belonging to {2,3}, k the number of low
odd digits, and e the octal width. The k-th slot is the head,
and slot e is the next free address. Let r count the remaining
bits of the current appendant. Take C equal to one plus the sum of
all appendant lengths, a constant for the table. The actual
strobe is

    t = R + 8^(e+1) · (1 + 8 · 2 · (r + C · T)).

For a head (r = 0), set R = T + 8^k. For a pending write, set
R = 4 · 8^e − (4 · (8^m−1)/7 + 1). The first octal 1 separates
R from the even upper field at every live appointment. The observer
can therefore recover r and T from t without a second register.

* At a head, visit tap 3k+1. This returns the actual logical bit.
  Change the current digit in T to its consumed value, then set r
  to the selected appendant length on a high and zero on a low.
* At a pending write, visit tap 3e+1. Its raw bit is the mask for
  the new address. Append a 6 to the high end of T when that mask
  matches the required data bit, or a 4 otherwise. Decrement r.
  The required bit comes from the fixed table at command k−1
  and position determined by r.

All appointments are on the original orbit. The added upper field
does not change the requested bit since the full period of each
selected tap divides 8^(e+1). The observer updates the clock. It
makes no edits to the Rule 30 row.

## Why the final date is recognizable

A pending slot in T is 2, 4 or 6. The unconditional head offset
8^k changes it to 3, 5 or 7 in R. A write residue uses only 3 and 7.
Thus [no live residue contains a 1](../../../Rule30/PentaReedDigits.lean).
The separator is followed by an even digit.

When the final slot has gone and there are no pending writes, k = e.
The same head offset now places a new 1 immediately before the
separator. [The digit test](../../../Rule30/PentaReedSignal.lean) succeeds.
For a computation first empty at command k, the first positive
test is after exactly 2k samples. In general, before command k there
have been m startup samples, k head samples and one per generated
bit. Their sum is 2k plus the current queue length. These counts
are used only to verify the walk.

## Verification

```sh
lake build Rule30.PentaReedMatch
python3 -m research penta_reed
python3 -m unittest discover -s tests -p 'test_penta_reed.py'
```

The example sampler reduces each requested tick by the proved period
of its moving ray. Independent native checks compare a different
representative, one period later. The full 297 billion ordinary
steps were not replayed. Tests check both outcomes and small
tables, with a separate cyclic tag interpreter. The universal result
is proved in Lean.
