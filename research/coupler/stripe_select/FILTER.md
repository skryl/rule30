# A program asks whether to keep its own result

A finite [two-bit program](LATCH.md) and a [growing register](../stripe_bank/QUERY.md)
now meet on one ordinary Rule 30 orbit. The program sends two bits
A and B. The register supplies a signal P from its current n lower
bits. One cell reports a mismatch. On each subsequent full return,
the lower word is present again and a higher register reads

```text
    if A = P then B else 0.
```

Both program outputs come from actual cells. The initial program
and the clock region can be prepared without knowing either
program input. The input address is one literal site. Two more
sites hold copies of the second input. The lower word is specified
separately. Changing a lower bit can change other cells of its
physical preparation.

## A one-instruction example

Start with two bits a and b. Run Set. It leaves a alone and
replaces the stored b with a OR b. Thus A = a and B = a OR b.
If the register signal is high the result is a. If the signal
is low the result is (NOT a) AND b.

The following is a finite replay with two lower bits x,y.
All four program inputs use exactly the same lower preparation
on each row of the table. P is x AND NOT y here.

| Lower bits xy | P | Result for ab = 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- | --- |
| 00 | 0 | 0 | 1 | 0 | 0 |
| 01 | 0 | 0 | 1 | 0 | 0 |
| 10 | 1 | 0 | 0 | 1 | 1 |
| 11 | 0 | 0 | 1 | 0 | 0 |

At tick 56 the two literal program operands appear. At tick 135
the comparison occupies rays 214121 through 214124. Ray j is
physical site j−t at tick t. At tick 136 ray 214123 reports the
mismatch. At tick 167 the two lower bits are back and the result
is visible at ray 214124. It appears there again every 32 ticks.

**Every input matters for every positive width.** The [clock phase](../stripe_bank/DEGREE.md)
makes the truth table for P odd. XOR the four columns of a
single row. This gives NOT P. For n positive, complementing this
table preserves its odd parity, since the number of rows is even.
The full table therefore has odd parity too. If any input were
irrelevant, pairing entries differing only there would yield zero.
Lean checks the parity and the resulting pairs of preparations,
with opposite readouts at every indicated full return.

## How to build the row

1. Run any list of the eight latch operations. Each takes 66 ticks
   and 128 initial cells. At every stage the current address and
   the stored bit appear on separate raw sites.
2. Add 67+d ticks for conversion, choosing d from 0 through 3 so
   the arrival has the desired phase modulo four. The last receiver
   uses a 16-bit word, 5927 for even d or 19707 for odd d. In the
   final three ticks the first boundary bit and the OR of the first
   two boundary bits are the same for all four live states. The
   second bit alone may differ.
3. Use these two common observations to prepare the western region
   backwards. In the east-moving frame, the last western site sees
   the OR. The preceding site sees just the first bit. Nothing
   farther west can see either component in that step. Consequently
   the same western preparation works for every execution.
4. At tick T = 66 × length + 67 + d the four rays ending at tap
   J of rank n contain P, A, 0, B. A tick later the third ray holds
   P XOR A. After S = 4 × 2ⁿ ticks the register contains the
   complement of the result. At T + 2S it contains the result.
   Starting at T + 4S the entire register including its eastern
   marker returns in the standard representation every 2S ticks.

## What can the answer drive?

For any such program, fix the second input. Suppose the two choices
of the initial address give different results. For every requested
number of receivers, arbitrarily far east of J in ray coordinates,
a family of that size undergoes simultaneous writes. In each pair
of runs the old bits agree and their replacements differ. All the
receivers in the family see identical three-cell inputs within
each run, and the same operations recur periodically. This applies
the [simultaneous copying theorem](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout.md)
to the computed register.

For Set, this hypothesis holds exactly when P OR b is high. Otherwise
the two stored answers agree. This says nothing about differences
that went elsewhere before the comparison. Even on a match, the
locations of the simultaneous writes can depend on the preparation.
The result does not select independently addressed destinations,
renew the program, or give the next request.

## Reproduce and audit

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_filter
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_filter
lake build Rule30.CouplerStripeSelectFilterCopy
```

* [Converter](../../../Rule30/CouplerStripeSelectFilterFrame.lean) · [arrival](../../../Rule30/CouplerStripeSelectFilterFlight.lean) · [literal outputs](../../../Rule30/CouplerStripeSelectFilterExit.lean)
* [All programs](../../../Rule30/CouplerStripeSelectFilterProgram.lean) · [common boundary](../../../Rule30/CouplerStripeSelectFilterSync.lean) · [meeting](../../../Rule30/CouplerStripeSelectFilterMount.lean)
* [Fixed exteriors](../../../Rule30/CouplerStripeSelectFilterPatch.lean) · [literal inputs](../../../Rule30/CouplerStripeSelectFilterPins.lean) · [execution](../../../Rule30/CouplerStripeSelectFilterRun.lean)
* [Full truth table](../../../Rule30/CouplerStripeSelectFilterTable.lean) · [repeated simultaneous writes](../../../Rule30/CouplerStripeSelectFilterCopy.lean)
