# A nine-state alarm criterion on eight-rule commands

For [every compiled two-counter program and starting configuration](../../double_relay_bobbin_track/overview/README.md),
one bit per raw cyclic-tag command and an eight-command rhythm suffice
to detect eventual exhaustion. The latch sets on a **high command**
while the source still has data. The test uses no known terminal date.

There are three distinct results.

* [Spur.counter and raw_iff](../../../Rule30/ForwardLoomSpurCounter.lean) prove
  the exact source criterion. [exact_bits](../../../Rule30/ForwardLoomSpurBits.lean)
  allows arbitrary samples after exhaustion.
* [Walker.exact](../../../Rule30/ForwardLoomSpurWalker.lean) takes one cell per
  command on the standard blank-tail Rule 30 Queue orbit. Its moving
  positions and the two unbounded integers used to schedule samples are
  **external**.
* [Receiver.supplied](../../../Rule30/ForwardLoomSpurReceiver.lean) implements the
  latch and a stationary physical alarm on a **different** Rule 30 row.
  Its western control encodes the entire supplied bit stream. No result
  transfers the samples autonomously from the Queue to this receiver.
  The receiver row does not have proved periodic tails for general inputs.

## What the latch counts

Let B = 2^b be the scale of the compiled alphabet. Store a count modulo
four, initially zero, and a flag for whether the preceding high was X,
initially false. The ninth state is a permanent alarm. The test on each
command uses its index modulo eight. A low does nothing. On a high use
this table.

| Command phase | Effect on a high |
| --- | --- |
| 2, 3, 6, 7 | Clear the X flag. |
| 0, 1 | Increment only when entering X, then set the flag. |
| 4, 5 | On entering X, latch if the count is b modulo four. Otherwise on entry reset the count to zero. Set the X flag. |

A whole X sweep produces one entry, even when it crosses arbitrarily
many table cycles. The Y records that it actually generates rearm
the next test. The intervening Z records are entirely low. See
[read_round](../../../Rule30/ForwardLoomSpurSweep.lean).
The [stride calculation](../../../Rule30/FlareTrackBeat.lean) gives exactly
b entries in phases 0 or 1 on halt, b+2 on the ordinary live stride
and b+3 on the larger live stride. The next entry is at phase 4 or 5.
[checked and live_before](../../../Rule30/ForwardLoomSpurPass.lean) show that
every live pass is completely silent and returns to the initial state.

## The moving clock

For the ordinary Queue take its panel period P. Start E = 0 and
L = three times the initial **binary** tape length. On command k set
j = 3k. Take one sample at ordinary tick

    T = P (E + 3 · 2^j)

at site T plus the panel tap indexed by j+1. If it is high, v is the
appendant at phase k modulo eight and d = 1. Otherwise v is empty and
d = 3. Advance by

    E ← E + d · 2^j + 2^L · body(v)
    L ← L + 3 · length(v)

Here body gives successive bits base-eight digits 4 or 6, low digit
first. The times strictly increase. The recurrence uses previous samples
and the fixed rules. It needs neither the current tape nor a comparison
of read and write positions. The two integers can grow without bound.

The [stationary Holly receiver](../../hidden_tile/holly_nine_program/README.md) uses
1,228,700 ticks per bit. After k bits its instantaneous detector fires at
1,228,700 k + 952 exactly when the latch is set. Every other tick is
clear. A high goes missing at site −869 at 1,228,700 k + 1,438 under the
same condition.

## Small raw checks

```sh
python -m research forward_loom_spur
python -m unittest test_forward_loom_spur
```

The replay uses payload 1011 and one selection pass with 10, 40 and 80
input letters. It executes the raw source and checks the moving clock
by its Queue rank equation. The short pass triggers on command 301,
counting from zero. The other two reset without triggering. These toy
pass tests illustrate the three lengths. The two-counter equivalence
uses the full compiled payload in Lean. The replay does not run a
Rule 30 cone.
