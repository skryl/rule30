# A Queue halt from two local samples

The [Queue](../../compass_queue/overview/README.md) front pair displays a fixed transition
at the end of the tape. At the first sample the pair reads 00, 10
or 11. At the next sample it reads **01**. The test uses one bit
of memory and only the two adjacent front cells. Neither the rear
pair's side selector nor a comparison of positions enters the test.

[The Lean theorem](../../../Rule30/ForwardBeat.lean) applies to every cyclic tag
program and finite input on the original encoding. The two sampling
instants come from [the moving marker clock](../rhythm/README.md).
The observer still has two persistent pairs, four origin walkers
and finite control. Its walker positions and the time separating
the samples can grow without bound. This result leaves an intrinsic
Rule 30 halt signal open.

## When to sample

For n consumed bits and remaining tape w, write

~~~
k = 3(n + |w|)
Q = 2ᵏ
~~~

P is the fixed strobe period. The marker tracks tap(k+2) on the
last rank of the next free digit. Between its returns at nominal
ages 136Q and 144Q, replace the ordinary 8QP-tick interval with
[two short intervals](../../../Rule30/ForwardBeatSplit.lean). Each uses
inward and outward speeds 128/512. The incoming walker reaching
the origin signals a sample and exchanges roles with its partner.
The second exchange restores the displacement required by the
original marker clock.

Sample at the two short returns, ages 140Q and 144Q plus the same
physical marker delay. The test runs after setup at each new marker,
independently of the command and write state.

1. Save whether the front pair differs from 01.
2. Signal a halt if the saved bit is set and the front now reads 01.

## Why this detects precisely the meeting

Every genuine read finishes before the first sample. During a
[write](../../../Rule30/ForwardBeatWrite.lean), the front holds both rays
strictly above tap(k+2). The interval of 4QP ticks toggles that
tap and [preserves both front rays](../../../Rule30/ForwardBeatAbove.lean)
at every phase. Both samples occur before the writer's first return.
The argument repeats for every output digit. A command with no
output leaves the same samples in the future.

Empty reads as an extra zero, which emits nothing. The next search
[settles at the first sample](../../../Rule30/ForwardBeatStop.lean), exactly
when the two pairs meet. By definition the contact has departed
from 01. At age 144Q, an odd multiple of 16Q, the new contact
lies at tap(k+4). This is at least two rays farther left. With the
same delay the old pair therefore reads [exactly 01](../../../Rule30/ForwardBeatPair.lean).
The transition completes before even the first front comparison.

The two sensors are passive. The change already occurs in the
unmodified physical orbit. The proof uses the continuation of a
read to bound its duration. The executable can stop as soon as
the transition appears.

## Independent replay

~~~sh
lake build Rule30.ForwardBeat
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_beat.py
python3 -m research forward_beat --rules 1,0 --word 1 --events 5 --verify
python3 -m research forward_beat --rules 1,0 --word 1 --events 5 --echo --verify
python3 -m research forward_beat --rules 01 --word 1 --events 1 --verify
~~~

On rules 1,0 with input 1, [the controller](forward_beat.py)
reads the generated one and writes a zero.

| Visit | First tick | First pair | Second tick | Second pair |
|---|---:|---|---:|---|
| Write one | 284,942 | 10 | 293,134 | 10 |
| Write zero | 2,291,985 | 11 | 2,357,521 | 11 |
| Meeting | 18,348,308 | 11 | 18,872,596 | 01 |

A direct AVX-512 replay checked 76 sampled pairs through the alarm.
The optional echo check continued through tick 28,834,068. On a
two-digit production 01, the front stayed on the same two rays
for both writes. The first sample pair repeated 11 and the second
repeated 00. No alarm occurred.
