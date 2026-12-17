# One crossing edit changes both the head and the report

On the [Clash](../clash/README.md) family, the same diagnostic flip
that silences the alarm also reverses the head read at the crossing.
The trace of the original head disappears permanently. At every
following command date through exhaustion, the edited orbit fails
the full Binary test at the actual rank.

## What is read

Let J be the selected command number, T its launch tick and P the
moving head tap J+1. A physical site with moving coordinate P advances
one cell east per tick. Let V be the tick at which the comparator
signal crosses P. The actual receiver watches the fixed sites 0 and 1.
It uses none of the auxiliary tests below.

To test a [delayed parse](../../../Rule30/QueueVetoCross.lean) at t ≥ T,
start with any candidate rank, queue and command row satisfying the
Binary parser and sharing the eastern header. Advance that row by
t−T ordinary ticks. Compare its moving cells from P through the
header with those of the observed row. The hypothetical command
row need not have a legal program history. This definition asks what
a projection of a past command can distinguish.

For every matching [equality board](../compare/README.md), the
[exact classification](../../../Rule30/QueueVetoCrossCut.lean) is as follows.

| Observed orbit | Matching ranks | Matching queues |
| --- | --- | --- |
| Original, t ≥ T | J only | Original head, any tail |
| Flip P once at V, t ≥ V | J only | Opposite head, any tail |

In this table the empty queue counts as leading one. The projection
alone loses the distinction. The full Binary parser on the original
orbit determines the entire queue uniquely.

At the crossing itself, the cell is the complement of the candidate
head for **every** command row at rank J with the common header and
the same delay. This follows from the [ray calculation](../../../Rule30/QueueVetoCrossRead.lean).
A different rank changes a more easterly ray. A changed survivor can
only affect more westerly cells.

## Where an empty candidate first differs

On an agreement input the Clash tape at J starts with 100001.
Its Binary body is 32 modulo 64. Its age therefore differs from
the empty age by an odd multiple of 2^(J+6). At every common delay,
the easternmost difference is exactly tap **J+6**. Counting tap
indices need not count adjacent physical cells.

[Boundary theorem](../../../Rule30/QueueVetoCrossEmpty.lean). Extend the
comparison interval west to any moving coordinate d ≤ P. An empty
candidate is possible exactly at rank J and only when d is strictly
east of tap J+6. Including that one additional test point rules out
every empty candidate. This fact diagnoses the projection. The
stationary alarm still uses the original two sites.

## Following the same edit to exhaustion

On a positive input with common alignment k from 0 through 541199,
V precedes command J+1. The [live command comparison](../../../Rule30/QueueVetoCrossResult.lean)
uses the actual command dates of the unedited simulation.

* At command J+1, any successful full parse of the edited orbit
  must give a strictly larger rank.
* At every later live command including the first empty command,
  any successful parse of the edited orbit must give J+1.
* On the unedited trajectory the only parse at exhaustion is the
  empty queue at rank 184905n+6535, where n is the number of pairs.

The [rank argument](../../../Rule30/QueueVetoCrossRanks.lean) is conditional
on a parse succeeding. It does not assert an alternative simulation.
The single flip at V also prevents every future alarm. All these
interventions are diagnostic. The autonomous run receives no edits.

This result still uses a second physical copy of the input pins and
a width-dependent comparison schedule. It leaves open whether an
edit at T, before the comparator starts, would silence the alarm,
and how an unknown decisive command could drive the same receiver.

## Checks

```sh
lake build Rule30.QueueVetoCrossEmpty
python3 -m unittest discover -s tests -p test_queue_veto_cross.py
```

The finite replay tests a short unit-stride singleton header with
the same Binary age formula. It compares 156 candidates at six
delays on both head values, including the one-cell intervention.
It tests the projection and its empty boundary. The full schedules
and the infinite conclusions use the Lean proofs.
