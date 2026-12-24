# Deciding whether a finite reader ever signals

A finite reader scanning the entire [Tint stream](../tint/README.md)
has a decidable alarm problem. This includes readers that only signal
halting and never identify individual appointments. The start time,
state count, initial state, transitions and accepting states can all
depend on the input.

**Consequence for the fixed source.** An effective compiler from each
CM2 instance to such a finite reader and starting offset, with an
eventual signal exactly for termination, would decide CM2 halting.
This contradicts [Dudenhefner, FSCD 2022, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
The [Lean reduction](../../../Rule30/QueueDialCodaResult.lean) proves
the finite test and the conditional implication. Undecidability is the
external theorem. The effectiveness assumption is essential. A
noncomputable choice of starting state could encode the answer itself.

This is an obstruction for passive finite-state reading of the stated
packet sequences. It gives no general restriction on Rule 30 or on
additional information from moving probes. The [Prism](../prism/README.md)
scheduler can store unbounded separations outside its finite control.

## Which streams are covered

[Feed](../../../Rule30/QueueDialCodaFeed.lean) permits any positive
base M. At positive times off the grid of multiples of M, the reader
gets a blank. On the grid, write the time uniquely as

```
M · 2ⁱ · (2d + 1).
```

The packet depends only on the current phase at rank i and the truth
of d = 0. The phases evolve by any fixed map on c states. This includes
rank modulo any positive integer, with or without first-visit flags.
The symbol at time zero may be arbitrary. Tint uses three phases.
Starting partway through the stream, even at a computed first command
date, is allowed.

## The finite decision

[Scan](../../../Rule30/QueueDialCodaScan.lean) augments the reader's
N states with one bit recording any alarm since its start. Keep three
pieces of information at record time rᵢ = M · 2ⁱ.

* The phase at i.
* The augmented reader state immediately after that record.
* A table Bᵢ taking each possible augmented state to its value after
  scanning the open interval from rᵢ to rᵢ₊₁.

The first table consumes M − 1 blanks. [Block](../../../Rule30/QueueDialCodaBlock.lean)
proves the following recursion on the words represented by the tables.

```
Bᵢ₊₁ = Bᵢ   ·   ordinary packet of phase i   ·   Bᵢ
```

To advance the actual reader, apply Bᵢ and then the next record packet.
To advance the table, use the displayed composition. No future packet
positions have to be searched. The three pieces together have at most

```
c · (2N) · (2N)^(2N)
```

possible values. A repetition with the alarm bit still clear proves
that it will remain clear. [Bound](../../../Rule30/QueueDialCodaBound.lean)
proves the finite count. [Decision](../../../Rule30/QueueDialCodaDecision.lean)
proves both directions of the test, including alarms that happen
between records. Its starting record has rank 1 + floor(log₂ start)
for positive start and rank 1 at zero. The bound is intended for
decidability and can be extremely large.

## Independent replay

```sh
lake build Rule30.QueueDialCodaResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_coda
python3 -m research.queue_dial.coda.queue_dial_coda
```

The Python replay starts at the first record at or beyond the offset.
It composes a suffix of the preceding block to initialize the reader,
and stops at a report or the first repeated table and state. The tests
compare with direct finite scans for every transition table and alarm
mask of a two-state, one-color reader starting in state zero. They
also cover three colors, a physical Tint prefix, and offsets above
2^1024. The arbitrary-length conclusion comes from the Lean proof.
