# The same target receives a late nonlinear write

Three individually selectable cells supply x, the complement of h,
and d. Every other initial site is fixed. Rule 30 writes
**F = d XOR h** at tick 25. The same right-moving storage site shows
F again at tick 17,968. Two controls arrive after a chain of 642 linked
operations. The new target at tick 18,005 is

```text
G = F XOR ((NOT x) AND h)
  = d XOR (x AND h)
```

The first line is a physical reuse test. In a separate trial, substitute
any bit f for the first write at tick 25. At tick 17,969 the two controls
are still x and h. Change just those two cells to any u and b, then let
Rule 30 run for another 36 ticks. The result is **f XOR ((NOT u) AND b)**.
The three substitutions need no relation. The ordinary computation
uses none of them.

A companion theorem follows the **first departure from the periodic
background** on an unbounded sequence of target rays in the
[28-tick machine](../mini/README.md). Restoring one departure changes a later
nonlinear operation and every subsequent contact. These are explicit
fixed schedules. The proof does not give general addressing or a
universal machine.

## Replay

```sh
python -m research mini_contact 011
python -m research mini_contact 011 --replace 1 --controls 1 0
python -m research mini_contact --contacts 20
python -m research mini '' --fresh
python -m unittest discover -s tests -p test_mini_contact.py
```

The three input bits are x, h, d. The first example writes 0, then 1.
The second example replaces the 0 with 1 and sets the late controls to
1 and 0. Changing any input bit changes exactly one physical cell at
initialization. Each run uses direct Rule 30 updates.

## Raw inputs, one storage ray and two readings

A ray i means physical site i + t at tick t. Start with the
all-11 row R from [Mini](../mini/README.md), operand 1, after nine ticks in
coordinates moving right one cell per tick. Put x on ray −16,
NOT h on ray −25696, and d on ray −25736. These are the only
variable cells. The fixed left background is periodic with period
11510 below −25736, and every site at or above 2 is blank.

| Tick | Ray | Reading |
|---|---:|---|
| 0 | −16 | x |
| 1 | −16 | NOT x |
| 19 | −42 | NOT x entering the next operation |
| 23 | −25736 | d |
| 24 | −25736 | NOT d |
| 25 | −25736 | F |
| 17949 | −25656 | The 642nd linked write, x |
| 17967 | −25682 | x received |
| 17968 | −25736 | F restored |
| 17969 | −25736 | NOT F |
| 17969 | −25685 | x |
| 17969 | −25721 | h |
| 17976 | −25696 | h |
| 17977 | −25696 | x XOR h |
| 17995 | −25722 | NAND(x,h) |
| 18004 | −25736 | NOT d |
| 18005 | −25736 | G |

All intermediate linked writes are proved, including the first
at tick 1 and the last at tick 17,949. For k from 0 through 641 the
result at tick 28k + 1 on ray −16 − 40k is also the next operand
at tick 28k + 19 on ray −42 − 40k.

The transfer to the late operation uses the ordinary orbit.
The separate substitution theorem is checked on a full 73-site cone.
It proves sensitivity to both late controls and to the earlier
target, even if only that target is changed at its original write.
The content of the storage cell can vary between readings.

## Recurrence

The period P = 2^25738 suffices for every observed ray. The late control
test still works after waiting any additional multiple of P between
the first and second operations. Replace only the written G with z in
another trial. At every later tick nP + 25 with n positive, the target
then reads z XOR ((NOT x) AND h). In particular the ordinary orbit goes
from G back to F. The replay omits these astronomical waits. The proof
uses the period bound behind a blank front.

## The first departure controls later contacts

This comparison uses the unshifted 28-tick program row, which starts
nine ticks earlier than the three-site computation. Allow any finite
list of m records and either input bit. Choose an integer a ≥ 94m.
On ray −25696 − 40a the first departure from the uncut stock occurs
at tick 28a + 9, at physical site −25687 − 12a. On the preceding tick
the three inputs to the update read 000. On the uncut stock they read
011. The resulting contact is 0 instead of 1.

Keep the departure (h = 1), or restore only this cell to 1 in a
diagnostic copy (h = 0). Let u be the program operand at stage a.
Both values of u occur arbitrarily far out, on the same original
orbit. With the time and location of the contact taken as zero,
the following are single-site readings.

| Elapsed ticks | Physical displacement | Reading |
|---:|---:|---|
| 17967 | +17981 | u, independent of the change |
| 17976 | +17976 | h |
| 17977 | +17977 | u XOR h |
| 17995 | +17969 | NAND(u,h) |
| 18004 | +17964 | 1 |
| 18005 | +17965 | u AND h |

In parallel, at every elapsed time 28k and displacement −12k,
the site reads NOT h. Thus this single change reaches every
later contact on a new ray. These are the ordinary row's first
departure times. The altered row may differ earlier. A short finite
check on a repeating 13-bit word proves this propagation, including
all later times past the long calculation.

At a common period 2^(25738 + 40L), the same contact samples and
two-target readings repeat for every k with a+k ≤ L. This holds
on the unedited row and on the row with the one initial intervention.
The computation at the later targets and the continuing stream of
contacts are two effects of the same departure.

## Lean

Import `Rule30.MiniContacts`. The namespace is
`Rule30.Diagonal.Packets.Mini.Contact`. The generated constants are
small packed windows. The long checks run in Lean's kernel.

| Claim | Main theorems |
|---|---|
| Fixed background and three independent sites | [spelling](../../../Rule30/MiniToffoli.lean), [fixed](../../../Rule30/MiniCorridor.lean) |
| All 642 handoffs and the final product | [corridor](../../../Rule30/MiniCorridor.lean), [product](../../../Rule30/MiniToffoli.lean) |
| The same cell returns and accepts two new controls | [first_update, restored_target, direct, reuse](../../../Rule30/MiniReuse.lean) |
| Exact late cone | [before_gate, at_gate](../../../Rule30/MiniLate.lean), [packed certificate](../../../Rule30/MiniLateData.lean) |
| Delayed writes, replay and return | [repeat_gate, delayed_use, gaps, back_again](../../../Rule30/MiniArchive.lean) |
| First departures after an arbitrary program | [activation, trigger](../../../Rule30/MiniFirst.lean) |
| Later nonlinear readings | [functions, unbounded](../../../Rule30/MiniFunctions.lean) |
| All subsequent contacts | [spread](../../../Rule30/MiniSpread.lean), [contacts, together](../../../Rule30/MiniContacts.lean) |
