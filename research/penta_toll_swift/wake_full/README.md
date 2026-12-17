# A recurring full adder and two local alarms

Three input bits A, B and C give their exact binary sum at every
tick `34 + 8n`. The two answer bits take part in the very next
Rule 30 update. A three-cell test distinguishes carry propagation
from carry generation by its first report time. A second test
reports whenever the answer is three. Both tests have arbitrarily
late reports on positive inputs and no reports on negative inputs.

The seed is the seventeen-cell patch `1ABCAAB1000000001`, starting
at site 0 and read toward the east. Both tails are zero. Each letter
is copied literally from the input. Every evolution below is
ordinary Rule 30 except for the separately marked diagnostic runs.

## Replay

```sh
python3 -m research penta_toll_swift_wake_full 011
python3 -m research penta_toll_swift_wake_full 111 --reverse-carry 2
python3 -m research penta_toll_swift_wake_full 110 --reverse-carry 2
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_full.py' -v
```

The replay evolves every tick through 66 by default. Use
`--through` to extend it. The tests cover all eight inputs and
independently check the detectors on complete light cones.

## Where the bits are

Ray j means site j−t at tick t. The [full adder](../../../Rule30/PentaTollSwiftWakeFull.lean)
stores the answer on three consecutive rays.

| Ray | Value at every tick 34 + 8n |
| --- | --- |
| 27 | Carry K, high when at least two inputs are high |
| 28 | Zero |
| 29 | Sum bit S, the parity of A, B and C |

Thus `2K + S = A + B + C`. At the following tick, ray 29 holds
`K XOR S`. This is high exactly when the three inputs are not all
equal. A complete 30-cell prefix repeats after eight ticks from
tick 33. The initial row beyond this prefix cannot influence the
calculation. The proof evaluates the finite prefix inside Lean's
kernel and propagates the return to all future ticks.

## Which alarms sound?

| Input ABC | Answer KS | Carry first heard | Both bits first heard |
| --- | --- | ---: | ---: |
| 000 | 00 | Never | Never |
| 001, 010, 100 | 01 | Never | Never |
| 011, 101 | 10 | 6 | Never |
| 110 | 10 | 14 | Never |
| 111 | 11 | 14 | 34 |

Every listed positive recurs exactly eight ticks later, forever.
A first carry at tick 6 means C propagated through unequal A and B.
A first carry at tick 14 means A and B generated a carry. At the
second detector a report occurs exactly on the visits with both
answer bits high.

* **Carry.** Take `x(t) = 9 − t + [t mod 8 = 6]`, where brackets
  denote one for true and zero for false. Require a zero at the
  current position and a one at the previous position. Also require
  a zero two sites west of that previous position on its row.
* **Both high.** Take `x(t) = 28 − t + [t mod 8 = 2]`. Require a
  one at the current position. On the previous row the previous
  position and its two western neighbors must all be zero.

Only the site depends on time. The [patterns](../../../Rule30/PentaTollSwiftWakeFullAlarm.lean)
are fixed and checked at every tick from 1 onward. The
[complete report sets](../../../Rule30/PentaTollSwiftWakeFullResult.lean)
include the transient before the eight-tick cycle.

The recurring paths move west by zero, one or two sites per tick.
For a **continuous single visit**, start at 9 or 28 and move one
site west on every tick except for one hold at tick 14 or 34
respectively. Each test is impossible on a unit-speed step by
Rule 30 itself. The [same comparisons](../../../Rule30/PentaTollSwiftWakeFullSteady.lean)
at that single hold recognize a carry and the answer three.

## Does a generated bit matter later?

The ordinary inputs 110 and 111 differ only at site 3. At tick 1
their complete rows differ only at site 4. All subsequent
differences therefore pass through [one generated cell](../../../Rule30/PentaTollSwiftWakeFullInput.lean).
The first input keeps the second alarm silent forever. The second
gives infinitely many reports.

The option `--reverse-carry 2` also runs a separate diagnostic.
At the third return, tick 50, reverse only the carry on ray 27.
The same conclusions apply at **any** return.

* The next output on ray 29 reverses. Two ticks later the entire
  thirty-cell prefix agrees with a run carrying the same K and a
  zero S at its returns. The sum bit stays cleared at subsequent
  returns. See [the reset proof](../../../Rule30/PentaTollSwiftWakeFullReset.lean).
* For 111 the former reports through tick 50 remain, then the
  second alarm is silent forever. For 110 the diagnostic creates
  exactly one report, at tick 51. These changes use the
  [original comparison](../../../Rule30/PentaTollSwiftWakeFullControl.lean)
  and [original physical path](../../../Rule30/PentaTollSwiftWakeFullPhysical.lean).

## What grows

Different [numerical answers](../../../Rule30/PentaTollSwiftWakeFullSpread.lean)
cause recurring fresh writes at **every** higher counter level
with delay 8, 16, 32 and so on. The same statement holds in
the [single-carry comparison](../../../Rule30/PentaTollSwiftWakeFullTransfer.lean)
when S was high. At arbitrarily distant digits, two equal old
target bits receive different generated controls and become
different on the next update. This happens in every half-period
after the digits settle, even when their addresses differ.

The adder uses three fixed input bits. The growing counter is
causally downstream. No instruction sequence has been shown to
use its high digits as the next low operands. The two alarms
recognize the arithmetic predicates in the table. Neither is a
general source-program halting test.
