# Timing and arithmetic

[Reading guide](../README.md#reading-guide) · [Book, p. 63](https://rule30.computer/rule30-computer.pdf#page=63) · [Interactive circuits](https://rule30.computer/#circuits)

## Where can two counts go?

A [24-tick walk](../research/watch_head/walk/README.md) visits every pair of natural
numbers infinitely often. A [mixed-radix clock](../research/compass/radix/README.md)
can choose different updates on equal counter inputs. In a separate
[three-write circuit](../research/compass/duet/README.md), a header chooses the
order of the operations. The goal is independent control of two
unbounded counts on a single run.

## Counting with position and time

**Can it remember more than a fixed number of states?** A
[signed counter](../research/general/weighted/README.md) stores an integer in a reader’s
position. Give it a word of pluses and minuses. A three-pass encoding
tests equality of their counts with two scheduled cell reads. A
quadratic-size encoding uses just **site 14** at a tick determined by
input length. Lean proves both tests.

**Can a later instruction use a zero test?** Yes. A [scheduled zero test](../research/general/zero/README.md)
converts a delay into a fresh trit. With one fixed pair of follow-on
packets, the zero case takes 432 ticks and the positive case takes 444.
The test uses up the count. The input length determines when to sample.
A separate layout emits one trit per unit of delay and finishes with zero.

**Can one register direct another?** A [two-register branch](../research/forward/borrow/README.md)
decrements A modulo its width. A physical bit records whether the
original A was zero. On zero the circuit preserves every digit of B.
Otherwise it decrements B modulo its own width. Both widths are
arbitrary. Later passes repeat this calculation on the original operands.

**Can the next instruction use the new values?** A [two-bit zero
test](../research/compass/borrow/README.md) controls a signed register. Both new
values return every 64 ticks. Together they count down by one.
Another circuit [transfers units](../research/watch_head/split/README.md) back
and forth and counts laps without bound. Its balances have a fixed total.

**Can the tested word have any length?** A [word-wide test](../research/compass/pulse/README.md)
takes two ticks plus one per bit. On zero, a carry reaches arbitrarily
distant digits of a second register over time. Otherwise a chosen number
of digits retain their values between visits. The word under test stays fixed.

**Can it branch repeatedly?** A [loop of conditional tests](../research/general/branches/README.md)
uses the last result to choose which of two polynomials to test. Any fixed
nonempty list can repeat indefinitely, with a periodic left tail and a
blank right tail. The controller carries one bit. The operands in the
repeating program are fixed.

**How much arithmetic can the machine do?** A [polynomial compiler](../research/general/polynomials/README.md)
supports signed integers, addition, negation and multiplication at arbitrary
depth. A physical cell at the origin tests whether the result is zero.
With an externally supplied witness, a fixed polynomial can verify membership
in any given computably enumerable set. The open step is performing the
unbounded search within a single orbit.

**Can a count be added to another number?** A [register of any chosen
precision](../research/general/accumulator/README.md) advances at each poll. At the first scheduled
zero, its phase is the initial value plus the signed count, modulo the
register size. The observer decodes the bits at this last poll.

**Does the timing information ever reach a physical gate?** Yes. A
[four-cell clock](../research/general/weighted/README.md#can-a-rule-30-gate-itself-use-the-timing-difference)
tracks count parity. The final collision computes its NAND with a trit
predicate. A separate [rolling register](../research/general/wake/README.md) shows all 16 binary
gates at once and feeds two results into later gates. An external
decoder can recover every earlier set of outputs from the final row.

**Can the program use a clock again?** Yes. A [40-cell clock](../research/general/clocks/README.md)
supports seven timing instructions. In a repeating program, a single
bit selects a delay of 1,524 or 1,548 ticks. A [four-phase clock](../research/general/clocks/README.md#test-a-residue-then-write-it-back)
can test a count modulo four and write the answer back. Lean proves that
changing a single site can change every later read of the repeating bit.

## Comparing two lengths

**Rule 30 compares two unbounded lengths.** Set one flipped bit on
the left and one 31-cell patch on the right. A fixed nine-cell window
reports [less than](https://rule30.computer/#circuits?demo=growth&mode=junction&word=1%2F2&t=4141),
[equal](https://rule30.computer/#circuits?demo=growth&mode=junction&t=4141)
or [greater than](https://rule30.computer/#circuits?demo=growth&mode=junction&word=2%2F1&t=4141).
Step forward four ticks. Site 3 now holds the equality bit.

This gives a precise answer to the finite-state question.
The [Lean proof](../research/general/junction/README.md) shows that no finite automaton reading
the input once from left to right can reproduce that bit for every
pair of lengths, even with a separator. The reader watching Rule 30
needs no deadline. It waits for the first of three local patterns.

**The answer can start another program.** When the left length is at
most the right, [a receiver](../Rule30/JunctionControl.lean) loads the
answer into a counter. The two examples below use identical control
cells and the same commands, `00101`.

| Inputs | Site 3 at tick 4,145 | Counts starting at tick 4,983 |
| --- | --- | --- |
| [1 and 1](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&t=4983) | 1 | 1 → 2 → 3 → 0 → 0 → 1 |
| [1 and 2](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&word=1%2F2%2F00101&t=4983) | 0 | 0 → 0 → 0 → 1 → 2 → 0 |

[Flip only the equality bit](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&flip=1&t=4983)
in a comparison copy. The first run now follows the second sequence.

## Subtraction and reuse

**Four subtractions use the same digits.** A six-bit example shows
[3 → 2 → 1 → 0 → 63](https://rule30.computer/#circuits?demo=growth&mode=fourpass&t=1566).
The [general proof](../research/general/four/README.md) covers any finite width. Two low digits
determine which subtraction borrows from the higher digits. A fifth
subtraction can require a second such borrow.

| Experiment | What to watch |
| --- | --- |
| [A bit changes the delay](https://rule30.computer/#circuits?demo=growth&mode=rhythm&t=738) | Three live cells set a [45, 63 or 81 tick delay](../research/watch/fifteen/README.md). Flip the last decision to report at 808 instead of 819. |
| [AND sets the speed](https://rule30.computer/#circuits?demo=growth&mode=rate&t=360) | The receiver sees four blocks or zero. The resulting bit feeds a NAND. |
| [A count selects a digit](https://rule30.computer/#circuits?demo=growth&mode=stagger&t=300) | [One marker](../research/watch/stagger/README.md) determines when to remove a block and which moving digit to use. |
| [Read after reset](https://rule30.computer/#circuits?demo=growth&mode=compass&t=2690) | [Two counts](../research/compass/overview/README.md) reset to zero. A later XOR still distinguishes them. |
| [XOR starts a counter](https://rule30.computer/#circuits?demo=growth&mode=port&t=671) | In a [different layout](../research/compass/feedback/README.md) the XOR controls the next counter and its later writes. |
| [Subtract twice](https://rule30.computer/#circuits?demo=growth&mode=twopass&t=1272) | The [low digit](../research/general/twice/README.md) sets the time of the borrow into all the others. |
| [Subtract one](https://rule30.computer/#circuits?demo=growth&mode=borrow&t=624) | `101000` becomes `100111`. Each [written digit](../research/general/diamond/README.md) controls the next borrow. |
| [Add one repeatedly](https://rule30.computer/#circuits?demo=growth&mode=quarter&t=180) | Two binary digits [carry](../research/watch/quarter/README.md) every other step. Any of 16 instructions can combine them. |
| [Count twelve-cell blocks](https://rule30.computer/#circuits?demo=growth&mode=distance&t=330) | Twelve blocks give the first report at 360. [Compare two lengths](https://rule30.computer/#circuits?demo=growth&mode=far&t=330) to deliver a [gate into NAND](../research/watch/far/README.md). |
| [Write before choosing](https://rule30.computer/#circuits?demo=growth&mode=addressed&t=1918) | A [moving address](../research/general/traveling_dispatch/README.md) chooses between a fresh write and the complement of its neighbor. |
| [Two marked gates](https://rule30.computer/#circuits?demo=growth&mode=marked&t=117) | The [first two hits](../research/quick/echo/README.md) deliver any two gates in sequence. The clock keeps running. |
| [Far NAND](https://rule30.computer/#circuits?demo=growth&mode=outpost&t=274) | A [distant register](../research/quick/remote/README.md) can also [apply OR or NOT](https://rule30.computer/#circuits?demo=growth&mode=remotegate&t=275) or [bring a bit back](https://rule30.computer/#circuits?demo=growth&mode=returnline&t=248). |

**What the comparison leaves open.** An unbounded comparison goes beyond a
finite scanner. To match a universal machine we still need to reuse
growing memory under the control of the computation itself for
arbitrarily many steps. The [proof plan](../research/project/proof_plan/README.md) discusses several
routes and distinguishes them from [finite register control](../research/transit/parity/README.md).

## Countdown circuits and distant gates

**A reset can leave a readable record.** Start the same four commands
from [12](https://rule30.computer/#circuits?demo=growth&mode=compass&t=2690)
or [13](https://rule30.computer/#circuits?demo=growth&mode=compass&word=13%2F1101&t=2690).
Both counters reset to zero, then reach one and two. At tick 2,690
three cells read `100` or `101`. Step once. The middle cell now gives
1 or 0, distinguishing the original counts. The [proof](../research/compass/overview/README.md)
covers a family of arbitrarily delayed comparisons.

**Two input lengths can start the same program.** A countdown
feeds a three-state register through an [89-cell connector](../research/general/counted/README.md).
With XOR on 11, both routes compute zero.
The [short route](https://rule30.computer/#circuits?demo=growth&mode=counted&state=3&t=684)
turns it into state 0. The [long route](https://rule30.computer/#circuits?demo=growth&mode=counted&t=684)
turns it into state 2. Both reach site 1101 at tick 684. All program
and receiver cells are identical. Only the second run reports, first
at tick 2,865. A true XOR would give state 1 on both routes.

[Distant gates](../research/quick/jump/README.md) cover all sixteen Boolean functions
and choose an 8- or 16-tick return. A [parity detector](../research/quad/carry/README.md)
copies its previous result to two inputs of the next controller.
[Transfers to increasing sites](../research/quad/rising/README.md) prove an effect
between successively farther addresses in separate comparisons.

## Arithmetic that changes its next input

**[Choose which amount grows](../research/watch_head/equity/README.md).**
Start with U at least V. When they differ, V gains one. When they
agree, a gate adds one or two to U. The next comparison reads the
new amounts. [Try the two gains](https://rule30.computer/#circuits?demo=growth&mode=equity&t=3912).
The gap can start arbitrarily large, but after the first tie it stays
between zero and two. A separate [wide comparison](../research/watch_head/scale/README.md)
can [change a fifth amount](../research/watch_head/feed/README.md).

**[Compare two changed amounts](../research/watch_head/cascade/README.md).** Start with
A = 3 and B = 2, then increase B. Equality makes the writer lower V.
Start with B = 4 and the writer lowers U instead. In both runs U and V
start at 6 and 5. The next comparison uses the new numbers and writes
[00](https://rule30.computer/#circuits?demo=growth&mode=balances&t=3584)
or [11](https://rule30.computer/#circuits?demo=growth&mode=balances&word=3/4/6/5&t=3584).
The [first test](../research/watch_head/compare/README.md) uses the whole amounts.

**[Keep both amounts through the next operation](../research/watch_head/renew/README.md).**
Each endpoint moves eight cells outward between observations. The lengths
and two physical parity bits determine the numbers. Watch
[129 and 130 become 260 and 260](https://rule30.computer/#circuits?demo=growth&mode=renew&t=2089).
The initial address determines the order. It alternates thereafter.

**[Return a bit to the other word](../research/compass/gray/README.md).** A
[countdown](../research/compass/tally/README.md) feeds a growing count. Interleave the
two words to get the Gray code of the count. At every step only one
bit changes. [Follow the changed bit](https://rule30.computer/#circuits?demo=growth&mode=gray&word=2/0&t=12544)
when it selects the next address in the opposite word.

**[Count by arrival time](../research/quad/tally/README.md).** A signed count shifts the
arrival by 46 ticks per unit. At a nonnegative count the test chooses
which of two cells to complement. The instruction tape can add or
subtract. It is prepared in advance.

---

Next · [V. Growing storage](storage.md)
