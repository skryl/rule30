# The depth comparison crosses the generated head

The [Depth orbit](../depth/README.md) already carries a running
Bobbin queue and a stationary equality detector on one row. During
one particular five-bit write, the **actual moving head rank** also
carries a single bit equal to the result. This holds for every pair
of depths. Neither the initial patch nor the receiver changes.

## Which cell

Let k=W+6 as in Depth. This is the command with generated head 1
that appends X after at least N+1 actual writes. In the moving
frame, compare the normalized clock readings for that tape and
for the same tape with just its head replaced by 0. Their rightmost
difference is exactly rank k+1. The [second reading](../../../Rule30/QueueDialTideTwin.lean)
parses at the same address with the same tail and a wait of
3·2^k for a skip. It is a comparison reading on the same clock,
outside the authentic path of visits.

At ordinary tick t the corresponding physical cell is
`tap(k+1)+t`. Write S for the delay and A for the launch site,
and set m=A−33−tap(k+1)−S. The [rank bound](../../../Rule30/QueueDialTideRank.lean)
and [flight bound](../../../Rule30/QueueDialTideFlight.lean) give

    337 ≤ m ≤ S−200
    visit(k) < S < 2S < visit(k+1)

The contact tick is C=S+33+52·floor(m/78)+slots[m mod 78].
The [literal theorem](../../../Rule30/QueueDialTideRead.lean) proves

    visit(k) < S+10 < C < visit(k+1)
    row(C, tap(k+1)+C) = 1  iff  the queue eventually empties

This identifies a physical intersection between the two calculations.
The stationary detector still looks only for two consecutive zeros
at site 2. It needs no knowledge of m, C or either tap.

## How the signal reaches every ray

The equal case sends a 320 pulse west at S+33. Every 52 ticks
the pulse moves 26 places west. A ray moving one place east per
tick therefore sweeps 78 relative positions per period.
The [transport proof](../../../Rule30/QueueDialTideCross.lean) handles all 78,
including crossings that need more than the leading ten cells.

Starting with the ten known bits, a [one-tick lemma](../../../Rule30/QueueDialTideStep.lean)
checks each possible two-bit eastern extension. The width can grow
by one per step up to 19. The [table](../../../Rule30/QueueDialTideTable.lean)
covers 118 dates and 226 possible words in total. Lean checks
every transition and one high on each ray where the periodic
background has a zero. The unequal branch stays on that background.

## What one edit tests

At a [slightly earlier tick](../../../Rule30/QueueDialTideEnable.lean) E,
with S+10 < E and 28 ≤ C−E ≤ 170, the same moving rank has a
high on both branches. A separate experiment clears that single
cell and resumes Rule 30. The [veto](../../../Rule30/QueueDialTideVeto.lean)
keeps the receiver quiet forever, including on the equal branch.

The [result](../../../Rule30/QueueDialTideResult.lean) compares the edit with
the zero-head reading advanced by exactly E−visit(k) ticks.
They agree from the edited site all the way east. Only one cell
is changed, so the western flank is still the original one.
At every later authentic visit starting with k+1, the edited row
rejects every tape at that address. There is no claim that the
edited orbit follows a new valid execution.

The enabling high is on the periodic wall. The two operand sizes
still drive the masks in parallel. The intervention proves a veto
at the generated rank, leaving open whether the live queue can
supply the decision itself. General local halting remains open.

## Verification

    lake build Rule30.QueueDialTideResult
    python3 -m research queue_dial_tide
    python3 -m unittest discover -s tests -p test_queue_dial_tide.py

The Python check reconstructs both Lean tables. AVX-512 replay on
shortened Depth rows verified the natural crossing, the edited
crossing and the receiver through 20 ticks beyond the expected
date on all 78 residues for each of (0,0), (0,1), (1,0), (1,1).
These are representative rays m=390 through 467. The actual
generated-rank placement and infinite silence are proved in Lean.
