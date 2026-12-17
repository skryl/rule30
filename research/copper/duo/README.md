# One queue launch, two independent bits, one fixed alarm

[Result](../../../Rule30/CopperDuoResult.lean) gives one Rule 30 installation
per input length. The last two input bits change **two separate cells**
in the finite patch. After arbitrarily many queue writes, all four
cases arrive at the same command on the same tick. The receiver fires
on 00, 01 and 10. On 11 the source writes forever and the receiver
stays silent.

The result covers a particular family of cyclic tag computations. The
contact command is fixed by length. Its two decision bits come from
the input. The six following guard bits are generated during the run.

## What the source does

Use rules `(10, 0)`, with phases numbered from zero. Write `A = 10`.
Take any positive even r and start with `0101 A^r 0 a b`.
The first four commands append two zeros. Each of the next r pairs
writes A. The next zero is discarded. At command `K = 5 + 2r`
the queue is in phase one with tape `a b 00 A^r`.

The guard requires phase one, prefix `a b 001010`, and at least one
of a and b low. [Guard](../../../Rule30/CopperDuoGuard.lean) excludes every
earlier launch. [Writes](../../../Rule30/CopperDuoWrites.lean) checks the actual
moving-row parse and duration of each pair write.

| a b | Tape four commands later | Source outcome | First report |
| --- | --- | --- | --- |
| 00 | `A^r` | empty at K + 4 + 3r | S + 72 |
| 01 | `A^(r+1)` | empty at K + 7 + 3r | S + 72 |
| 10 | `A^r 0` | empty at K + 5 + 3r | S + 72 |
| 11 | `A^r 0 A` | productive pair cycle | never |

On the first three tapes, the high of every pair arrives at phase one.
Each pair becomes one zero and the zeros drain. On the last tape, the
extra zero before the final pair shifts its high into phase zero.
After the even number of remaining zeros have drained, A reproduces
itself every two commands. [Quiet](../../../Rule30/CopperDuoQuiet.lean) excludes
the guard forever on this branch. The positive guard predicts eventual
exhaustion while the queue is still live.

## Why all four dates agree

[Time](../../../Rule30/CopperDuoTime.lean) proves a general fact about the
Binary clock. Any program and any common input prefix give identical
elapsed strobe counts up through the first command after that prefix
when the two continuations have equal length. The prefix fixes all
preceding writes and the continuation length fixes their append costs.

Let e be the odd strobe count at K. The installation computes an odd
stride P from length alone, satisfying `1 + P e = 0 mod 2^(K+301)`.
After one setup tick, each strobe takes P ordinary Rule 30 ticks.
The shared contact time `S = 1 + P e` is a whole return of the
prepared strip. The [encoding](../../../Rule30/CopperDuoEncode.lean) has a
fixed periodic western background and a blank eastern background.
Its only varying cells at a fixed length are a at `31 − S` and
the complement of b at `29 − S`.

## What crosses the interface

At S, the [rank K + 1 tap](../../../Rule30/CopperDuoContact.lean) is site 31
and reads a. Site 29 reads the complement of b. The proof identifies
site 29 as a transported input contact. It does not identify that
contact as the rank K + 2 tap.

The [sender](../../../Rule30/CopperDuoPanel.lean) has Canal phase four through
site zero. Sites 1 through 31, low bit first, hold `0x018b50c7`
plus a at bit 30 and the complement of b at bit 28. The actual eastern
extension begins with a high or with at least four zeros. Each active
case produces the same westbound packet. The quiet case enters a
closed set. The [simulation](../../../Rule30/CopperDuoSimulation.lean) rules
out earlier alarms from the initial row onward. Its detector tests
one fixed [187-cell word](../../../Rule30/QueueVetoGeneratedDetector.lean)
at −170 through 16 every tick. The detector needs no clock date.

In a separate diagnostic copy, reassigning either or both contacts
at S produces the corresponding NAND response through S + 72.
Reversing site 31 also invalidates every parse with the old head.
The ordinary executions have no interventions.

## Replaying the checks

Run `python3 -m research copper_duo` for the smallest example. Run
`python3 -m unittest discover -s tests -p test_copper_duo.py` to
compare all four schedules, the two input sites and all contact
reassignments. The physical replays start at contact and use actual
anchor extensions for K = 9 and 13. The long preparation, all-time
quiet behavior and unbounded family are proved in Lean.

This is a scheduled two-input decision. A general cyclic tag halt
signal would need to handle generated decision data and an unknown
number of earlier commands without installing a separate opportunity
for each possible date.
