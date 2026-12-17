# Two independent clocks control a write on first contact

Install the same pair of [cubic timers](../../../Rule30/ForwardLoomBobbinCubicClock.lean)
with arbitrary independently supplied values i and j. Follow them
with a single target residue 0. The unmodified five-rule cyclic tag
system empties iff i = j. The target is written as soon as either
timer finishes. Neither timer needs a bound on the other.

At the next sweep boundary the entire tape is `0000000010000`
exactly in the equal case. This record has a single high, at index 8.
Its absolute command phase is 3. The record drains in 14 commands.
Editing just its following zero to one instead gives permanent
survival. Of all thirteen possible one-bit edits only indices
0, 3, 5 and 8 preserve exhaustion. These are diagnostic edits of
the generated binary tape, separate from the original execution.

## First contact

Use the fixed [X/Y substitution](../race/README.md) to
install the [FIFO](../fifo/README.md)

    C(i,4) C(j,4) 0

where C(n,4) delivers four copies of 3 after 2n ordinary sweeps.
The initial tape has at most 30(35i³+35j³+9)+21 bits. After
loading, the first contact occurs at sweep 2 min(i,j). The compiler
does not calculate this date. A low target, in fact any word of
residues 0, 1 and 2, stays in place through every pair of earlier
sweeps.

* At simultaneous contact eight threes advance the write phase to
  3. The target writes one high at that phase. The eight single-zero
  appendants and the target's five-bit appendant form the 13-bit tape.
* At distinct contact four threes advance the write phase to 4.
  The unfinished clock preserves that phase when it occurs to the
  right. When it occurs to the left, it has already advanced one
  ordinary sweep. Either way the target writes residue 4. One
  further sweep leaves a nonempty word without 3 at phase 4.
  The [survival invariant](../depth/README.md) then
  applies forever.

The second case uses an additional translation identity. Starting
one step earlier on the phase circle subtracts one from every
written residue and the next write position. The next ordinary
state of the unfinished clock has no 4, even after that extra
sweep. Thus starting at phase 4 produces no 3. See
[Meet](../../../Rule30/ForwardLoomBobbinMeet.lean) for both arrival orders
and arbitrary low targets, [Result](../../../Rule30/ForwardLoomBobbinMeetResult.lean)
for the exact first empty command and
[Edit](../../../Rule30/ForwardLoomBobbinMeetEdit.lean) for the complete
single-bit test.

## Raw replay

| Timers | Input bits | First contact | Generated record | Outcome |
|---|---:|---:|---:|---|
| 5,5 | 17991 | 50660 | 50715 | Empty from 50729 |
| 5,6 | 21591 | 62040 | 62150 | Permanent survival |
| 6,5 | 21591 | 62040 | 62150 | Permanent survival |

    python -m research forward_loom_bobbin_meet 5 5
    python -m research forward_loom_bobbin_meet 6 5
    python -m unittest discover -s tests -p test_forward_loom_bobbin_meet.py
    lake build Rule30.ForwardLoomBobbinMeetEdit

This is a source comparison. It leaves no reusable active clock
on the unequal branch and supplies no Rule 30 implementation.
