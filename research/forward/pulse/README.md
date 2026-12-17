# Reading Queue by following pulses

Two adjacent cells suffice to follow the first returning one on
[Queue](../../compass_queue/overview/README.md). A finite controller picks the direction
of travel each tick. Two timing units set the lengths of the waits.
An optional second pair obtains the starting scale directly on
the same orbit. With that pair the observer needs only the two
fixed program dimensions and the chosen alarm.

The observer deals with ordinary emptiness and with a one at a
marked instruction. All readings come from the unchanged Rule 30
trajectory. Selecting the times, multiplying the two growing
timing units and synchronizing the pairs are still external
operations. A fixed local halt detector remains open.

[Lean statement](../../../Rule30/ForwardPulse.lean) ·
[Pair](../../../Rule30/ForwardPulsePair.lean) ·
[Command](../../../Rule30/ForwardPulseRead.lean) ·
[Synchronization](../../../Rule30/ForwardPulseSync.lean) ·
[Replay](forward_pulse.py)

## What the sensor does

A ray moves one site right per tick. The pair parks by following
the same two rays. At the start of a search the right site is an
even number of rays below the source. The sensor never measures
that number.

1. Follow the two rays to the right until the right bit is 1.
2. Starting on that same tick, move left by one per tick while
   the pair reads 01.
3. At the first departure from 01, select the right ray if its
   bit is 0. Otherwise both bits are 1, so select the left ray.
   Park the pair and retain the selected side.
4. At the bell, read one bit on that side.

If the old first one was distance D below the source, contact
occurs at tick ⌊D/2⌋. The pair then covers distances 2⌊D/2⌋
and 2⌊D/2⌋+1. Its selected ray is exactly D. An odd contact can
occur on the very first tick with a right 1. The proof includes
that case.

## Two bells

Let P be the program period, d the payload width, j the current
Queue address and L the tape length. The controller stores a
cyclic slot and two timing units

* U = P·2^j
* V = U·8^L

At each command the first window lasts 8U ticks. If the first
bell reads 0, the head is one. Otherwise wait another 10U ticks
and repeat for 8U ticks. A second 0 means the head is zero.
A second 1 gives the empty alarm.

| Head | First touched depth | First bell | Second touched depth | Second bell |
| --- | --- | --- | --- | --- |
| One | j+3 | 0 | Skipped | Skipped |
| Zero | j+1 | 1 | j+3 | 0 |
| Empty | j+1 | 1 | j+2 | 1 |

At each window opening the first lower one marks the indicated
depth. This follows from the power of two dividing the stream
index. At the bell 8U ticks later, the rightmost change is
exactly at depth j+3. The old bit is 1 at every contact. It
therefore reads 0 precisely for the deep case. The [gate
proof](../../../Rule30/ForwardPulseGate.lean) also bounds the time to
contact strictly below 8U.

A one at the marked instruction can be reported immediately at
the first bell. When continuing, hold for the remaining 18U.
Both nonempty branches finish after 26U on precisely the same
pair. The next pulse starts from there. Equal-length tapes give
identical clock settings at the same step even on opposite
heads.

## The waits

With a single pair, initialize V from the input length class as
in [ForwardDelay](../delay/README.md) and U from P. Load the
program on the upper rays. Begin the first window (17+16d)P
ticks after initialization.

The current head and slot select appendant length m and body B.
A zero head selects m=B=0. After the command wait

* (94+112d)U + BV on a one
* (96+112d)U on a zero

Advance the slot and multiply U by 8 and V by 8^m. For the
single pair these waits place every first window exactly
(17+16d)U ticks after the actual Queue launch. This alignment
is a [proof invariant](../../../Rule30/ForwardPulseEvent.lean). The
operational controller keeps neither elapsed time nor the
address.

## Removing the input measurement

A [scout](../../../Rule30/ForwardPulseScout.lean) starts at ray −2 on
the same orbit. Take U=P, open its first window at 17P and
follow the command procedure with d, m and B all set to zero.
This pops each original input letter in order. The first empty
reading gives U=P·8^(initial length), exactly the required V.

A second timer rings first at 64P. In each interval the scout
reports before the bell and the next window begins strictly
after it. On a nonempty report, schedule the next bell 448U
ticks after this one. At the first bell following an empty
report, release the main pair. It has been moving right along
the upper edge since tick zero.

The main pair loads the program after release. Every command is
now delayed by an additional 64V. Add 64(8^m−1)V to each wait
to preserve that delay after an append. Only the finite program
and the current bit choose the coefficients. The [shift
proof](../../../Rule30/ForwardPulseShift.lean) accounts for changes of V
on the same physical orbit.

## Independent replay

```sh
make orbit_fast
python3 -m research forward_pulse --verify
python3 -m research forward_pulse --one --verify
python3 -m research forward_pulse --rules '1,' --events 3 --mark 1 --direct --verify
python3 -m research forward_pulse --rules '' --word 10 --events 3 --direct --verify
python3 -m unittest discover -s tests -p 'test_forward_pulse.py'
```

With rules 1,0 and input 1, the scout takes 55 raw samples.
The main pair takes 138, including the program. It reads one,
a generated one, a generated zero, then empty. The generated
one reaches the marked slot's bell at tick 1,243,392. The
ordinary empty alarm occurs at tick 22,542,592. With the
input scale supplied, one pair reaches the ordinary alarm
at tick 14,153,984.

The default simulation reduces times using the period above
each touched ray. The direct option disables this shortcut.
The native verifier independently replays every sample at
its full physical time and checks the complete initial gap
of every pulse.
