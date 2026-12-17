# Detecting the fourth-turn Bobbin marker at site two

Two equal-length strings feed one [Bobbin Mark](../../bobbin/lace_mark/README.md)
queue and one [Lead](../lead/README.md) comparison on a single
Rule 30 row. Their common decision crosses the exact moving cell
that distinguishes the two possible command heads. A fixed detector
reads **two consecutive zeros at site 2** from initialization.

* On equality the head appends a zero. The crossing occurs during that
  command. The queue empties before the first report.
* On inequality the head skips the append. The queue grows without
  bound along a subsequence, and the detector stays quiet forever.
  The crossing can occur after the skip has finished.

The [installer](../../../Rule30/QueueDialWeftLayout.lean) uses the two literal
operands, their common length and the five-rule table. The report
requires no command count, moving address, start signal or timeout.

## Location and timing

Write N for the common length. The queue tape has 450N+166 cells.
Let P be the [Seal](../seal/README.md) period computed from the
header and tape length. The following numbers depend only on N.

    J = 1300N + 428
    U = P · 2^J
    S = 143 U (floor(4 · 2^(40N+31) / 143) + 2)
    k = 4N + 1 + S
    T = S + 33N
    A = 80 + 286k − 19
    D = T + 149 + 572k

The [calendar](../../../Rule30/QueueDialWeftTime.lean) puts the launch
of command J before tick S. Its table entry is a single zero.
The actual queue head is one exactly on equality. At tick T the
Duet port yields the same bit. At tick T+28 a positive instance
has a westbound wave with word 320 at A. A negative instance has
an indefinite periodic shield. The first positive report ends at
D. The [alarm proof](../../../Rule30/QueueDialWeftAlarm.lean) accounts for
every tick and verifies that command 1340N+464 has already emptied
the positive queue.

At each authentic visit the [moving clock](../../../Rule30/QueueDialWeftTwin.lean)
admits a unique decoded tape and unique positive wait for a live
command. The alternative head with unchanged tail has a genuine
parse on that very clock. Its rightmost disagreement with command J
is the tap at rank J+1. This establishes the moving coordinate without
consulting the detector.

## Physical checks at the crossing

At T+28 the rank is G cells west of A. The
[bounds](../../../Rule30/QueueDialWeftBounds.lean) give

    1238N + 382 ≤ G ≤ 4U + 144.

Every right-moving ray beginning m places west of A with
156 ≤ m ≤ G has a [certified contact](../../../Rule30/QueueDialWeftCross.lean)
using the [Surge](../surge/README.md) table. Its bit is the
command head. For m=G the contact lies exactly on the moving tap.
All these contacts precede completion of a positive append.

Each diagnostic below changes one bit on a separate copy.

* Flip the tap at the command launch. This reverses the bit observed
  at the exact tap contact. Flip that contact instead, and the entire
  half-line from the tap east agrees with the advanced alternative
  head. See [the alignment proof](../../../Rule30/QueueDialWeftResult.lean).
* At every negative contact, flipping the low gives a first report
  between D and D+44. For m congruent to 44 modulo 78,
  [both directions](../../../Rule30/QueueDialWeftGain.lean) work at D.
  Changing the high then suppresses every report. Such a contact
  lies within 77 cells east of the exact tap in moving coordinates.
* Each contact edit also [spoils the moving parse](../../../Rule30/QueueDialWeftReject.lean)
  at every subsequent authentic visit of index at least J+1.
  No alternative tape parses at those addresses. This includes
  exhaustion on equality and infinitely many visits on inequality.

The comparison is still a separate computation on copies of the
operand bits. The alignment does not show that changing the head
at launch reverses the eventual stationary report. Two-way control
at the precise tap is conditional on its residue. The theorem covers
the Mark input family, with a very large width-dependent delay.
Universality and a general halt detector remain open.

## Verification

    lake build Rule30.QueueDialWeftResult
    python3 -m research queue_dial_weft
    python3 -m unittest discover -s tests -p test_queue_dial_weft.py

The calendar checks use the full integers and all pairs through
width three. The AVX-512 replay shortens S to zero while retaining
the literal header, encoded tape, comparator and receiver.
Five inputs cover 405 contacts and 251 single-cell trials through
D+55. These shortened runs check signal transport. The timing of
the real moving rank and infinite silence are Lean results.
