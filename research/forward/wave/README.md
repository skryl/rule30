# A westward collision reads the Queue input

On the original [Queue](../../compass_queue/overview/README.md) encoding, a fixed word on
**one right-moving ray** triggers a train of westward 01 pulses. The
first pulse starts a read. At a collision, the next arriving pulse
brings a label distinguishing a one, a zero and the end of the scan.
On reaching the end, the pulse continues to a previously untouched
tap. The subsequent powers of two reach every deeper tap in order.

The [Lean proof](../../../Rule30/ForwardWave.lean) covers all programs and
finite inputs. This provides the initialization and timing for an
alternative to [Join](../join/README.md) steering. It does **not**
report a cyclic tag halt. A read of the initial tape ending in a
marker occurs even when the tape will never empty.

The physical bits, 01 strips and writes occur on one undisturbed
Rule 30 orbit. The trigger history, messages and relay state are
auxiliary. In particular recognizing a pulse's ancestry is part
of this reader. A freely translated local halt pattern on these
same starts is [excluded](../../general/cook/README.md).

## Where the trigger comes from

Put r = tap(0). Let P be the program's strobe period. Starting at
any tick, adding P complements ray r and preserves all higher rays.
At least one of r+1 and r+2 must have least period P. Otherwise
both return after P/2 since P is a power of two. The XOR added
to r by the higher pair would then repeat twice, returning r at P.

Choose a qualifying ray. If the distance to r from
the source is D, let h = floor(D/2). Read the same length-P word
on this ray on every input. Its first full match in the preceding
P readings occurs at tick P+h. Subsequent matches are P ticks
apart. The word starts at phase h of a program-specific reference
sequence, independent of the tape. The two candidate rays are
exactly the higher inputs visible to r from the preceding row.

[Periods](../../../Rule30/ForwardWavePeriod.lean) ·
[Physical trigger](../../../Rule30/ForwardWaveClock.lean)

## A message can travel only through 01

For a matching tick b+h, start the message at r. At distance i from
the source the physical reading is at tick b+floor(i/2) on ray −2−i.
Expect a one at even distance and a zero at odd distance. The first
mismatch consumes the message. The right test comes first when
two tests share a tick. Each next pair is one site west at the
following tick.

The enable at any site is the conjunction of all preceding passage
tests. In a diagnostic replay, reversing **any one** of those
readings prevents delivery of that message, regardless of later
readings. On an ordinary orbit, the passage tests are precisely the
[physical nearest-one scan](../../watch_head/contact/README.md) starting at the
first possible stopping ray. The skipped cells always pass. Every
reached cell, including the last, has its old value complemented by
Rule 30 at passage or one tick later.

Write O for the encoded start age. At emission number s the collision
occurs at tap(j) exactly when O+s is an odd multiple of 2ʲ. A message
therefore reaches this site every 2ʲ emissions and ends there on
alternate visits. These indices and ranks classify the observations
in the proof. The reader receives neither.

[Strip](../../../Rule30/ForwardWaveStrip.lean) ·
[First arrival](../../../Rule30/ForwardWaveCadence.lean) ·
[Raw read and write](../../../Rule30/ForwardWaveLiteral.lean)

## How the next pulse knows the symbol

Keep one visited bit on each collision ray. A passing message
counts visited rays modulo three. Suppose an activation collides
at rank j. For each k below j there is a collision at k exactly
2ᵏ emissions later. Hence by the next arrival at j the message
has seen all j previous taps, with no others. Its count identifies
the case.

| Residue | Decoded | Forward the activation |
| --- | --- | --- |
| 0 | One | At this arrival |
| 1 | Zero | At the fifth arrival |
| 2 | End | At this arrival, changing its label |

At any age up to 2ⁿ the earlier collisions need at most n visited
bits in total. No ray number, position comparison or free-running
clock is needed. Relays also remember whether one activation is
pending and at most four more arrivals. Each handoff goes to the
first departure farther west on the current pulse.

For an input of m bits, the emitted digits are the input, then
one extra zero. Delaying the last digit until another digit arrives
discards that tentative zero at the end. The end handoff strikes
a fresh tap at age 2^(3m+4). At each such pure power the first
subsequent message to reach the same ray proceeds to the next tap.
This leaves a sequence of collisions available for further
one-way operations.

[Visited rays](../../../Rule30/ForwardWaveRecord.lean) ·
[Actions](../../../Rule30/ForwardWaveRead.lean) ·
[Complete scan](../../../Rule30/ForwardWaveScan.lean)

## Replay

~~~sh
lake build Rule30.ForwardWave
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_wave.py
python3 -m research forward_wave --rules 1,0 --word 10 --verify
~~~

On this input the first two real decisions were at ticks 2,313
and 6,411. After 985 collisions on eleven distinct rays, the new
handoff struck ray −41 at tick 252,179. The [reader](forward_wave.py)
checks the trigger on every tick. An independent AVX-512 run checked
all 2,660 passage and contact cells, a full trigger period and the
return of the entire suffix governing the trigger.
