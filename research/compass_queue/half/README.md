# A nonregular marked language with three one-way heads

The four cyclic rules are `01`, empty, empty, `1000`. Mark a one
at instruction 2, indexing from zero. On inputs $(1000)^n$ the program
marks exactly when $n$ is positive and **not a power of two**. For
example, three blocks mark at step 18, six at step 54, and twelve at
step 126. Four or eight blocks run down to the empty tape silently.

On both the [Queue](../echo/README.md) and the [Ring](../../compass/ring/README.md)
there is a read-only observer for this family. Three cursors move only
forward through the same record sequence. Their controller uses one bit
at each cursor and tests whether two cursors coincide. They have no
external schedule of dyadic thresholds. On the Ring, the bit comes from
a single cell on ray $+2$.

This gives a strict improvement over a [single finite receiver of Ring
record colours](../../compass/ring_color/README.md), even one allowed to use every
record and wait past the end. The three cursors can be arbitrarily far
apart, and selecting records requires an unbounded comparison of blank
runs. The observer is external to Rule 30. Its answer need not occur
at the actual marked launch. The positive result concerns just the
stated input family and gives no fixed local or universal detector.

## Why this source separates the receivers

Starting at phase zero, one pass over $(1000)^n$ appends $(01)^n$.
A second pass appends one `1000` for each pair of `01` blocks. An
even number of blocks leaves phase zero and half as many blocks as
before. An odd number leaves phase two. With at least one surviving
block this is a mark, and with no blocks it is silent.

All distinct input prefixes consisting of whole blocks are distinguishable.
For $m<n$, extend both by $2^n-m$ blocks. The shorter becomes a power
of two. The longer has length in blocks strictly between $2^n$ and
$2^{n+1}$. Thus even an automaton with arbitrary answers off this
family needs infinitely many states. In particular the full marked
language of the four rules is nonregular.

## From Rule 30 to one bit per block

Use the original strobe, every 32 ticks on Ring and the fixed header
period on Queue. On each strobe, start at ray $-3$ and count blank
cells moving left until the first one. Keep the first observation and
then only new strict records. Number the records from zero. Each $t$
below is a strobe number, with ray $r$ at ordinary site $Pt+r$.

* **Ring** reads the complement of the cell on ray $+2$ at record 0
  and then at every seventh record. This cell is one exactly at colour
  zero. At a block boundary it reads emptiness. A one followed by zero
  advances by one record, and each zero advances by two. Thus the first
  $n$ readings are lit, and the next one is dark.
* **Queue** keeps the strobe phase modulo three. At record 4 and then
  at every seventh record the bit is lit when the phase is one ahead
  of the preceding record. Each complete block advances seven records
  here too. After $i$ blocks the fourth gap is $2^{12i+6}$ inside a
  block and $2^{12i+3}$ at the empty suffix. These are respectively
  one and two modulo three. The calculation works on every Queue
  header, including the installed four-rule program. No program memory
  is read by this detector.

The physical proofs identify successive records with adding the lowest
set bit to the stream clock. This arithmetic generates test streams.
The three cursors do not receive the clock or its set bits.

## The three cursors

Start A, B and C together. At a dark reading stop silently. Advance
all three together once and repeat this check. Advance A once more.

1. Whenever B and C coincide, stop silently if A is dark. Otherwise
   advance C alone until it meets A.
2. Signal if A is dark. Advance A once and signal if it is now dark.
3. Advance A once more and B once. Return to step 1.

At each rendezvous of B and C, A is at twice their index. After C has
caught A, the next chase doubles the index of A. The dark reading is
therefore silent at 2, 4, 8 and successive doubled indices. An
intermediate dark reading signals, including one between the two moves
of A. The first two silent checks cover the empty input and one block.
All three cursors stop at or before the first dark reading.

## Proof and replay

[Source](../../../Rule30/CompassQueueHalfSource.lean) and
[Limit](../../../Rule30/CompassQueueHalfLimit.lean) prove the source criterion
and nonregularity. [Race](../../../Rule30/CompassQueueHalfRace.lean) proves the
coincidence controller, [Stream](../../../Rule30/CompassQueueHalfStream.lean)
the common record indexing, and [Ring](../../../Rule30/CompassQueueHalfRing.lean),
[Gap](../../../Rule30/CompassQueueHalfGap.lean) and
[Board](../../../Rule30/CompassQueueHalfBoard.lean) the two physical observations.

```sh
python3 -m unittest discover -s tests -p test_compass_queue_half.py
python3 -m research compass_queue_half --bound 128
python3 -m research compass_queue_half --replay queue --blocks 1
python3 -m research compass_queue_half --replay ring --blocks 1
```

The arithmetic check compares each detector with direct tag execution.
The one-block replay uses ordinary Rule 30 throughout and checks the
measured windows with the native runner. Queue uses the verified
one-empty-rule carrier for replay, at 32 ticks per strobe. The four-rule
header has 44 bits and would require $2^{48}$ ticks per strobe. The
one-block physical checks are silent cases. Larger inputs including
positive cases are covered by the arithmetic checks and the Lean proofs.
