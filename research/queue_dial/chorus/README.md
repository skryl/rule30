# A live queue turns mixed inputs into a common train of flags

On [Collision](../collision/README.md) each four-bit token is a
flag `0110` or a quiet token `0001`. Now supply **any nonempty
binary label**, including arbitrary mixtures and arbitrarily many
leading quiet tokens. A flag doubles on each pass. A quiet token
reproduces once. At certain fixed **command numbers** the generated
queue head reflects the OR of every input bit.

On a positive label, a real earlier high meets its own blocker and
the local transmitter stays silent for the whole 72-tick delivery
window. Changing only the blocker at the meeting releases the packet.
A later actual high from a regenerated flag gets through to **sites
0 and 1**. Both positive and negative queues execute forever. The
fixed detector stays silent at every tick on a negative label.

The [Lean result](../../../Rule30/QueueDialChorusTiming.lean) uses a
scheduled final read. The assembly does not take the later bit
as an argument. **It uses the exact elapsed cost through the
chosen later command**, which is input dependent and can encode
the answer. The engineering problem of a receiver for an unknown
future halt remains open.

## A common source window

Use the same four appendants as Collision, in order, empty,
`0110`, `0110`, `0001`. Encode a high as `0100` and a low as
`0001`. No input contains `0110`. The first full pass generates
a flag at every high and a quiet token at every low. After r
further passes each high contributes 2ʳ copies.

For a word of n bits containing h highs and z lows, the total number
of consumed **tokens** when this generation starts is

    (r+1) z + 2ʳ h.

Choose any d ≥ 0 and put W = 2^(6+d), M = 2^(2n+14+d), K = M−W.
All positive labels present flags at every token index from K through
M−1. The all-low label presents quiet tokens there. These indices
are absolute, counting the initial tokens from zero.

For h > 0 choose r so that 2ʳ h < M ≤ 2^(r+1) h. Then
(r+2)n + W < 2ʳ. This places the entire window inside that
generation. Every quiet index there has form
(r+1)z + 2ʳ k + s with s ≤ z, so it cannot fall within the last W
indices before the multiple M of 2ʳ. The
[arithmetic](../../../Rule30/QueueDialChorusWindow.lean) and
[source invariant](../../../Rule30/QueueDialChorusFan.lean) require no
knowledge of the first high.

For five-bit inputs with d = 0 the two selected commands are
67,108,609 and 67,108,802 on every input. Examples from the replay
show why a fixed number of full passes would give a different test.

| Label | Generation at K | Token at K |
| --- | --- | --- |
| 00000 | 3,355,429 | 0001 |
| 00001 | 23 | 0110 |
| 10100 | 22 | 0110 |
| 11111 | 21 | 0110 |

## What actually travels

The first test uses command A = 4K+1. Prepare the
[collision gate](../../queue_veto/delivery/README.md) using **one fixed prefix**
of 191 bits, the last three bits of a flag followed by 47 flags.
The reference strobe is the age at A of this prefix minus the
initial tape age. On every positive input the real command has
exactly this prefix. Its arbitrary residual suffix adds a multiple
of 2^(A+192) strobes, preserving both incoming taps and all rays
needed for the gate and its 72-tick transmitter test. The actual
pair is `11`. Removing just the second at the meeting would allow
a packet `0x0adb`. No such edit is made during ordinary execution.

At J = A+193 the second high of another copy is at the head, or
the second zero in the quiet pair on an all-low label. The
[splice](../../../Rule30/QueueDialChorusLine.lean) calibrates rank J+1
against a hypothetical singleton zero and fits one input-free
receiver below that rank. It preserves every site strictly east of
the rank and all previous tap positions. The evolved cell supplies
the real payload. Flipping just this cell at launch rules out
every parse with the old head and reverses the all-time report.

Write T for 512 times the elapsed cost through J. A flight of
F = T+1 ticks reaches the receiver contact. The fixed first `01`
on a positive input occurs at T+F+72+129(T+F+1), with a broken
heartbeat a tick later. The entire earlier test ends before T.
Both conclusions cover all ticks from initialization with
533-periodic Canal on the west and blank east.

The earlier blocked transmitter and later outgoing wire are
distinct. Only the late wire has the stationary connection. The
initial patches can differ extensively. No general-purpose halt
test or unbounded waiting guarantee follows.

## Verification

```sh
lake build Rule30.QueueDialChorusTiming
python3 -m unittest discover -s tests -p test_queue_dial_chorus.py
python3 -m research queue_dial_chorus
```

The replay runs the actual cyclic tag program through the first
six passes on every label through five bits and uses generation
lengths to check the common window through nine bits at four
delay settings. The physical checks use short isolated gates
with prescribed separations and a separate two-link receiver.
The full tap positions, command dates and all-time statements
come from Lean.
