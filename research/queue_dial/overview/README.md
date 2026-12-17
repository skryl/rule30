# Reading a generated Queue head at one fixed site

For the cyclic program `(10, ε)` on the two inputs `1` and `10`,
observe **site 0 on every ordinary tick**, starting at initialization.
Report when the five most recent readings are `11011` in chronological
order. The first report ends on the generated marked one itself.
There is no launch counter, phase input or moving probe in this test.

| Initial tape | First deletion | First generated phase-one test | First report |
|---|---|---|---|
| `1` | `1 → 10` | tick 17, site 0 is 1 | tick 17 |
| `10` | `10 → 010` | tick 33, site 16 is 0 | never |

On the first input the entire new queue comes from the appendant.
The remaining transitions are `10 → 0 → ε`. On the second input the
machine alternates `10 → 010 → 10` forever. Every other command
appends a new `10`. Both initial inputs have a leading one and
execute a productive write. The second row of the table tests a
retained zero followed by a newly generated pair.

## Physical installation

Both patches use the same 533-site western Canal period and a blank
eastern period. In the direct version changing the input toggles
only site −17. The header `10` begins at −12. The first two Queue
addresses are −16 and −17 in the frame moving right at one cell per
tick. At every matching command-one age, the second address carries
the literal head, for either installation and any candidate tail.
This follows from the four-tick toggle and eight-tick return at that
address. Identifying which ages are genuine launches still uses the
Binary Queue invariant.

The ordinary column through tick 17 is

```text
                 0           12   17
input 1          000000000000111011
input 10         000000000000111010
```

In particular the two columns agree until the marked contact. The
last four bits of the positive contact also occur on the live input
ending at tick 19. No time-independent function of four contiguous
samples at this site can both fire at contact and stay silent on
the live input.

At tick 17 the entire live row is the phase-five Canal medium up
through site zero, followed by the least-significant-bit-first
integer 24. It enters the closed Canal set eight ticks later. The
column from tick 17 onward is bit `(t+1) mod 13` of `0x13d6`.
The proof checks every earlier window, all windows crossing the
join, and one complete period. This establishes silence indefinitely.

## Separate causal test

A second version also adjusts the western part of the positive
patch. It has the same contact and first report. In this prepared
version the *complete rows* at tick 17 differ at exactly one cell,
the marked head at zero. Clearing that cell before the reading on a
diagnostic copy gives the live column, including its previous
history, forever. The direct version lacks this property. Its edited
copy first reports at tick 24. The unmodified detector never edits
the automaton.

The installation is specialized to this pair and a known contact
date. The Python construction solves the western prefix backwards
from a common medium at that date. The Lean proof checks fixed
initial words by forward Rule 30 evolution. The guard cannot by
itself identify later marked commands at arbitrary positions. A
general sender would have to bring the event to the same local
interface with no advance knowledge of when or where it occurs,
and exclude false reports on every other computation.

## Verification

[Physical installation](../../../Rule30/QueueDial.lean) ·
[All-tick guard and intervention](../../../Rule30/QueueDialGuard.lean) ·
[Queue invariant and equivalence](../../../Rule30/QueueDialQueue.lean) ·
[Replay](queue_dial.py)

```sh
lake build Rule30.QueueDialQueue
python3 -m unittest discover -s tests -p 'test_queue_dial.py'
python3 -m research queue_dial --through 50000
```

The finite replay checks the ordinary light cone and the diagnostic
copy. The infinite guarantees come from the Lean proofs.
