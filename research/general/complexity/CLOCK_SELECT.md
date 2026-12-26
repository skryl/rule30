# A population test selects a register instruction

Start with any finite Boolean word and three independent register
bits A, B and E. On the same Rule 30 orbit the following cells appear
at times fixed by the length alone.

| Word | Ray −2049 at t | Ray −2048 at t | Ray −2052 at t+2 |
| --- | --- | --- | --- |
| All zeros, including the empty word | 1 | A | E XOR A |
| At least one high | 0 | NOT A | E XOR (A AND B) |

Ray i at time t is physical site i+t.
[Check.execute](../../../Rule30/SuccinctBalanceCheckWrite.lean)
follows the intermediate cells and both subsequent updates.
The input for the selector's last pin is the complement of E.
This single polarity choice is the same on both branches.
All observations above use an external clock. There is no claim
of an intrinsic halt, an arbitrary sequence of instructions, or
a new lower bound on explicit prediction.

## Initialization and clock

For n input bits set k to floor((n+1009)/1024).
Prepend six ones and pad the right end with zeros to length 20+1024k.
Every input bit controls one 715-site literal slot in the counter.
The remaining slots and the [589-ray converter](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerChecker.lean)
are independent of its value. The selector starts with p=0 and q=1.
One simultaneous local update of the 34-site selector and its
two-site western margin prepares the adjoining row. There is no
calculation of the population during loading.

Write m = 242+12383k and T = 8192m+425.
The converter's first contact is at T on the zero branch. Every
nonzero population delays contact by at least 52 ticks. The raw
update is at t = T+23. The last output above occurs at t+2.
For lengths 0 through 14 this is tick 1,982,914, site 1,980,862.

* [Check.history](../../../Rule30/SuccinctBalanceCheckLink.lean)
  preserves the western process up to contact, or forever on a disabled row.
* [Check.program](../../../Rule30/SuccinctBalanceCheckRun.lean)
  supplies all m earlier replies, one every 8192 ticks, for any two
  selector inputs p and q. The same file bounds the patch between
  all-zero and period-35 tails.
* [Check.gather](../../../Rule30/SuccinctBalanceCheckInputs.lean)
  proves the five neighboring bits at t. From west to east they
  are B XOR E, B XOR (A AND Z), 1, Z, A XOR NOT Z where Z is the
  zero test. The next row has three relevant cells. Their update
  writes the last column of the table.

These rows are explicit, with space and time linear in n.
The large constants arise from the 203-slot phase alignment and
the period of the register panel. The earlier register choices
are periodic. A further independent decision from the new output
would require additional physical control.

## Replay

Run either command from the repository root after building orbit_fast.

    python -m research.general.complexity.clock_select --backend avx512
    python -m research.general.complexity.clock_select --backend avx2

The command uses all eight settings of A, B and the raw last
pin with one word per branch. Each run samples 488 windows on
one unmodified orbit. The last three samples have widths five,
three and one. The expected values are computed only after replay.

## A compact code for the physical patch

[Check.Compact.runProgram](../../../Rule30/SuccinctBalanceCheckProgram.lean)
implements the same choice with a word given by literals,
concatenations and binary repetitions. This version has its own
alignment. Each source bit gets a group of 29 slots, one literal
and 28 low slots. The group advances the clock by a whole number
of periods, so there are just two physical group patterns. The
alignment formula above now uses n equal to 29 times the expanded
source length.

The compiler reverses concatenations as it substitutes these
patterns in physical site order. It preserves the count of every
nested repetition. A separate run of blank groups provides the
remaining alignment. Its binary count costs at most the source
code length plus a constant in binary digits.

[Check.Compact.bounded](../../../Rule30/SuccinctBalanceCheckProgram.lean)
bounds the actual encoded patch by 62,207 times the number of input
bits, including the three data pins. The bound is deliberately loose.
[Check.Compact.physically](../../../Rule30/SuccinctBalanceCheckInstall.lean)
identifies every site of its installation, including both tails.
The physical row can still be exponentially longer than its code.

    python -m research.general.complexity.clock_compact
    python -m unittest tests.python.general.test_complexity_clock_compact

The example constructs the encoded row for two zeros repeated
2¹²⁰ times followed by one high bit. It reports the external read
coordinates without simulating to that date. The tests also check
the code at individual distant sites against the raw slot patterns.
