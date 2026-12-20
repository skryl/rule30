# Two physical divisions with a shared marker

One ordinary Rule 30 row exposes two marker arrays. On the first, the
machine divides the input population by two when it can, keeping the
population intact otherwise. On the second it performs the same operation
on the generated first array. **Every second bit sits exactly 7,104 ticks
later and 2,448 sites west of its corresponding first bit.** At a completed
pair, removing the first high removes the second high, shifts the grouping
of every subsequent pair and reverses the all-time stationary alarm.

[Link.two](../../../Rule30/TrackSpoolQuotientLinkBoard.lean) proves the
two arrays and the alarm together. For a first array of even population
the second keeps exactly its second, fourth, sixth and subsequent
even-numbered highs. An odd population leaves the whole array unchanged.
The detector fires once precisely in the latter case. It monitors every
tick at fixed sites. Inspecting the two arrays requires an observer.

## Eight markers

Each input position has four slots. The display includes ordinary zeros
and uses a fixed order, independent of the branch. Position numbers in
the intervention start at zero.

```text
input        1    1    1    1    1    1    1    1
first     0000 1000 0000 0001 0000 1000 0000 0001
second    0000 0000 0000 0001 0000 0000 0000 0001   silent

edited    0000 1000 0000 0000 0000 0001 0000 1000
second    0000 0000 0000 0000 0000 0001 0000 0000   alarm
```

In the diagnostic copy the only externally changed cell is first-array
slot 15. One of the later surviving markers moves from slot 20 to slot
23. The last one moves from 31 to 28. The second grouping now emits at
23 instead of 31. The edited run follows a modified phase on the original
plates. It is a sensitivity experiment and need not be another valid
source run.

## How the paired probes work

The [seven control states](../../../Rule30/TrackSpoolQuotientLink.lean)
cover three branch classes. The input can have any pattern of blanks.
Only the number of highs affects its class.

| Input population modulo 4 | States during the scan | First division | Second division |
|---|---|---|---|
| 0 | 0, 1, 2, 3 | divide | divide |
| 2 | 4, 5 | divide | keep |
| 1 or 3 | 6 | keep | keep |

A preliminary pass measures the residue. Every high rotates the chosen
cycle by one, and every blank leaves it alone. Each position then has
four candidate slots, in order for states 2, 4, 6 and 0. The slot writes
a first high when the marker is present and the state matches. The
state-2 slot suppresses the second output. The other three pass it.

The [compiler](../../../Rule30/TrackSpoolQuotientLinkCode.lean) moves a
matching state to arrival 0 and saves the others at arrivals 1 through
7. The first physical probe is the same s34 plate in every slot. Its
cell at age 63, four sites west of the port, is high only on arrival 0.
The second probe uses s34 to repeat a high or s56 to suppress it.
These probe pairs and the recovery plates contain no copy of the input
marker. The initial preparation of the slot does depend on the marker.

A [one-cell switch](../../../Rule30/TrackSpoolQuotientTapRun.lean) at
the first probe exchanges arrivals 0 and 1 on s34, leaving all further
plates on schedule. In a state-0 slot, recovery then gives state 2 in
place of 0. The [suffix proof](../../../Rule30/TrackSpoolQuotientLinkCause.lean)
follows the replacement orbit through the remaining strip and detector.
[Every completed pair](../../../Rule30/TrackSpoolQuotientLinkWitness.lean)
on a successful input supports that diagnostic. There are exactly
`population / 4` choices.

Each slot costs 244 Octave operations. A board of N input positions uses
`8N + 120 + 244(4N) + 120` operations before its final receiver. Each
operation costs 3,552 ticks. Neither the dates nor the addresses depend on
which bits are set. [LinkRead](../../../Rule30/TrackSpoolQuotientLinkRead.lean)
gives the individual coordinate formulas.

## Programs covered

Represent two counters X, Y by a population of `2^X × 3^Y`. The
[two-command example](../../../Rule30/TrackSpoolQuotientLinkMachine.lean)
attempts two decrements of X and leaves Y intact. It halts if it cannot
make both decrements. The detector fires exactly when X starts at zero
or one. For larger X both commands succeed, and the proof gives the new
population and a silent detector for this pair of instructions.

The [single-order construction](../../../Rule30/TrackSpoolQuotientAlarm.lean)
supports every divisor D from 1 through 7 and any positive multiplier A.
For input population N the success output has population `A × (N / D)`
and the failure output has population N. It uses a preliminary scan and
one fixed block of A+1 single-cell outputs per marker. A single cell
also gives the branch, and the stationary alarm can test the destination
label. [Applications](../../../Rule30/TrackSpoolQuotientUses.lean) include
one instruction of any two-counter program and the fixed interpreter’s
copy order, D = 7 and A = 15. That order covers at least N+2 ordinary
instructions of the interpreter.

Both constructions consume preinstalled plates. The paired construction
uses a preliminary input scan and repeated local input settings to prepare
each four-slot group. It gives a causal connection across each probe pair.
It does not return the complete generated mask to a fresh scanner for an
unbounded number of commands. The interpreter’s copy order likewise ends
at its first order boundary. Universality remains open.

## Infinite field variant

A [second installation](quotient_field.md) keeps the two output arrays
and sends their decision into unbounded changing storage in place of
the stationary alarm. One generated survivor can control the readout
on every ray of that field. Reusing this result to choose the next
operation is still open.

## Reproduce

```sh
lake build Rule30.TrackSpoolQuotientUses Rule30.TrackSpoolQuotientLinkMachine
python -m unittest tests.python.track.test_track_spool_quotient
python -c 'from research.track.spool.quotient import linked; print(linked("11111111", erase=15))'
```

The Python replay uses the eight-state compiler, the command transitions
and the local Rule 30 probe flights. It does not step the full board for
millions of ticks. Lean verifies the continuous ordinary Rule 30 orbit,
including all intervening cells needed for each handoff.
