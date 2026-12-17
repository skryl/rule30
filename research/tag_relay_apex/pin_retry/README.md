# Losing a genuine halt packet and receiving the next one

One ordinary Rule 30 board sends **0110 repeatedly if and only if the
cyclic tag source eventually halts**. The source here is the
[ε, ε, 011 register](../tag/README.md), with its sixteen initial
words and at most seven occupied queue positions. A distant receiver
checks the four actual incoming bits. A single changed high at the
receiver makes that packet fail. Every subsequent packet passes,
including arbitrarily many copies that had already left the sender
before the loss.

The initial commands contain no loss choices or gate outcomes. The
[direct broadcast](../../../Rule30/TagRelayApexPinRetryBroadcast.lean) also
uses the same board independent of how many packets to observe or
which receiver to use. Changing the initial queue changes only sites
0 through 37. There is one [pair of periodic exteriors](../../../Rule30/TagRelayApexPinRetryPeriod.lean)
for every queue, with an existence bound on the western period.

## A live source and checker

[Live.correct](../../../Rule30/TagRelayApexPinRetryTag.lean) proves that
emptiness after six actual updates decides eventual emptiness on this
family. At that point the remaining orbits have period dividing three.
The register executes the six instructions in 104,280 ticks. A common
stationary command then maps its actual result to a sender state.
It is ready at tick 645,958. For example, initial 011 cycles without
halting. Changing just site 168 at tick 103,892 suppresses an append
and starts the halt train instead, by `Live.switches` and
`Live.alternate`.

One frame takes five identical-duration [pin](../pin/README.md)
visits. Physical sample k is read at site 42,512 at tick

    date(k) = 645958 + 541959 k + 440031.

In frame n the first four visits present data and the fifth presents
the decision. The receiver compares actual readings against 0110.
A mark that keeps the sender running is separate from the partial
match in the same register. A mismatch clears the match, while the
sender remains armed.

| Frame | No halt | Halt |
| --- | --- | --- |
| 0 | 0000, rejected | 1000, rejected |
| 1 and later | 0000, rejected | 0110, accepted when both highs arrive |

[Retry.check](../../../Rule30/TagRelayApexPinRetry.lean) identifies the
decision with the actual four bits under arbitrary site replacements.
Erasures cannot make ordinary data pass. Arbitrary malicious changes
can of course forge 0110. The decisions here are timed observations
of one physical bit at known visits. The proof in this layer makes
no claims about other ticks.

## Transmission and losses

Choose any positive count C. Set W = date(5C+4). Two versions use
[Beam](../../forward_loom/beam/README.md).

* In the direct broadcast, D = 101 · 2^(W+48). Read at site 42,512+D
  with delay D. The source has finished all C requested copies
  before this receiver starts. Theorems `channel`, `accepts`,
  `real_loss`, `recovered` and `already_sent` apply through frame C.
  The source itself continues indefinitely. D is chosen by the observer.
* In the [fixed-site version](../../../Rule30/TagRelayApexPinRetryBeam.lean),
  D = 101 · 2^(W+11). The receiver stays at 42,512 and the sender is at
  42,512−D. An inverse preparation reconstructs the entire receiving
  row at tick D. It depends on C and the input. The receiver guarantee
  then extends forever. The first C copies in this case also leave
  before the receiver starts.

Number the halt copies starting at zero. For any n < C, the actual
first high in copy n reaches the receiver at D+date(5n+6). Clear just
that site. From the altered row, with ordinary Rule 30 forever after,
the receiver decisions are at relative ticks 541959(5r+3). They are
high exactly when r > 0, within the stated range. The succeeding copy
appears at offsets 541959 times 4, 5, 6, 7. Thus rejection and retry
use the received data. A loss means a one-site diagnostic intervention,
without any prearranged blank on the command tape.

This is a finite-register sender and a delayed image of its channel
and receiver. The spacing is exponential. It does not connect the
unbounded Queue or prove unbounded cyclic tag simulation.

## Replay

```sh
lake build Rule30.TagRelayApexPinRetryPeriod
make orbit_fast preload_fast
python -m unittest discover -s tests -p 'test_tag_relay_apex_pin_retry.py'
python -m research tag_relay_apex_pin_retry 2 2 --lose 0
```

The [small tests](../../../tests/python/tag_relay_apex/test_tag_relay_apex_pin_retry.py) exhaust the
five-bit receiver truth table and check all erasure patterns over
three copies. The last command runs 5,419,590 physical ticks of the
already active sender. Its single edit is made only after observing
the high. The cyclic tag prelude and the exponentially long flight
are verified in Lean. They are outside this numerical replay.
