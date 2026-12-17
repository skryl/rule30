# A common test for Bobbin and larger tables

**Open problem.** We have a translation of every binary Bobbin tape to
two record types and a Rule 30 reader for that language. We also have
a sufficient physical signalling condition for any cyclic tag table.
We still need one construction satisfying the condition on the
whole input family of a universal source.

## What the reader does

Use the [five entries](../overview/README.md) 10000, 00100,
01000, 0 and 00110. Start at phase zero. A command pops one bit,
appends that phase's entry if the bit was high and advances the phase.
The source halts on the empty queue.

Write X = 01000 and Y = 00100. The [translator](../fifo/README.md)
sends zero to X and one to YX, surrounds the result with XXX and X,
then adds one zero. It contains no loop simulating the input.
The [Rule 30 installation](../../../Rule30/ForwardLoomBobbinMachine.lean)
uses this string and the constant Queue program header on blank tails.
The same initial row supports the whole run.

* `exactTape` proves the moving reader reports exactly on tapes
  whose original executions empty.
* `reportTime` proves every report corresponds to an empty original
  tape at command m − L, where m is the compiled command index and
  L = 45 + 10 times the input length + 15 times the number of ones.
  Physical tick t is greater than m.
* `visit` gives a genuine moving visit to every live source state
  after the first sweep. Once the first sweep ends, the decoded
  tape at command L + k equals the whole original tape at k.
* `equality` and `nonregular` transfer the [depth test](../depth/README.md)
  to the input language of the reader. No finite automaton reading
  that sequence of X/Y choices once can decide its answer.

The reader still tracks moving addresses, calculates the next
duration and checks membership in the sequence of genuine visits.
An arbitrary hit in between visits is irrelevant to this test.
A stationary circuit cannot depend on that filtering.

## Why a uniform observation deadline fails

On the direct Queue installation compare P repeated 5d + 8 times
followed by W or X, for P = 10000 and W = 00001. Both inputs have
the same length. W eventually exhausts. X always has data.
[Horizon](../../../Rule30/ForwardLoomBobbinHorizon.lean) proves the rightmost
initial difference is at a specific address c strictly west of
−(75d + 124). Left permutivity puts the rightmost difference at
c + t after exactly t steps, with agreement everywhere to its east.

Fix any site i and any deadline N. For some d the entire half-line
from i to the right agrees on both runs at **every** tick through N.
A correct detector at i must allow arbitrarily late alarms. This
argument applies to the direct installation. It leaves open a detector
which waits as long as necessary.

## What a sender must prove

[Relay](../../../Rule30/ForwardLoomBobbinRelay.lean) gives one sufficient
condition, `Wire`, for a programmed installation with the
[Flare receiver](../../compass_queue/flare/README.md). It starts at a resting
entrance at site 9 + 13n. The same Rule 30 trajectory can build
more entrances, moving 13 cells east per successful extension.
The number of extensions is unrestricted.

1. On exhaustion, reach an open entrance after a chain of extensions.
   Show that two copies of the six-bit packet 111101 pass this
   entrance at different phases modulo 11 after the opening.
2. On every nonhalting input, prove either that the extensions never
   stop or that a shield protects a reachable entrance before its
   first opening.

Neither hypothesis uses the detector. From them Lean proves that
exhaustion is equivalent to **00 at site 2 on consecutive ticks**,
and also to **0011 on sites −2 through 1 on one row**. On a live
input the clock stays intact forever. Both tests are continuously
enabled, with no external schedule. Other senders may be possible.

`drain` verifies this condition for both inputs 010 and 011 of
the two-command table (10, 0) at every station distance. For
[Bobbin on a growing entrance](../../flare/bobbin/README.md) an unrestricted
candidate gives a false positive on 01000. A working cable alone
cannot certify which computations send packets.

## Changing the table

`transfer` works for any program and only requires a sender on the
actual image of the input compiler. `bobbin` specializes this to
the two-record translation. [Eight phases](../../tag/eight/README.md) give
another source with the same receiver test. In each case the source
reduction and the physical sender are separate obligations. An
effective input compiler with fixed exteriors must be exhibited.
The conditional results do not claim either table is universal.

## The first new entrance

[SocketWire](../../../Rule30/ForwardLoomBobbinSocket.lean) checks the same
signalling conditions starting at the entrance built on tick 29.
The initial socket guarantees silence through construction.
The theorem `record` meets both conditions on the [X0 and Y0
inputs](../../flare/bobbin_single/README.md) at every distance, with the
unmodified generic Bobbin FIFO encoder. In particular, X0's last
two copies arrive in different phases. Y0 receives a permanent
shield.

This is a two-input result. On the same installation the live
tape X without the last zero still gives a false alarm.
