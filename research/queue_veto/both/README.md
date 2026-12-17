# A physical NOR of two generated queue heads

Two independent queue symbols, produced by different appends, are read
on moving rays. On the same four Rule 30 orbits, a fixed western
receiver reports exhaustion by **two consecutive zeros at site 2**.
[Lean](../../../Rule30/QueueVetoBothResult.lean) proves all four natural
verdicts and all twelve diagnostic variants, including every tick
before and between the interventions.

| Input values a,b | Initial tape | Generated pair | First 00 completes | Source behavior |
|---|---|---|---|---|
| 00 | 0101 | 00 | 686,131 | Empty at command 6 |
| 01 | 0110 | 01 | Never | State at 5 repeats at 12 |
| 10 | 1001 | 10 | Never | State at 6 repeats at 13 |
| 11 | 1010 | 11 | Never | State at 15 repeats at 22 |

The sole table is `[1, 0, 1, 0, 1, 1, 011]`. Among the first two
commands exactly one produces a. Among the next two exactly one produces
b. These become the heads of commands 4 and 5. Each live input settles
into a seven-command cycle.

## Physical evidence

| Event | Tick | Site |
|---|---|---|
| Command 4 reads a | 512 | 338,322 |
| Command 5 reads b | 1,280 | 339,088 |
| Receiver reads NOR | 10,546 | 337,794 |
| First possible missing high | 686,131 | 2 |

At each head, optionally flip the indicated site just after reading
it. The first flip leaves the second read unchanged on every input.
For flags i and j the receiver value is exactly

```text
NOT ((a XOR i) OR (b XOR j)).
```

In particular, **on any one fixed initial row**, independently
changing the two generated bits realizes the whole NOR truth table.
The ordinary orbits use neither edit. Every low receiver result gives
the exact 11-tick clock at site 2 forever. Each high gives its first
missing high at the common date. The site-2 detector can run from tick
zero without knowing any dates.

The four initial rows share all cells outside sites 337,802 through
337,817. The western tail has period 143 and the eastern tail is blank.
The full 16-bit Train phase varies with the job. An important limitation
is that initial site 337,807 **also** equals the eventual unedited NOR
on these four examples. The intervention proof holds that cell and all
other initial data fixed. It does not establish that the initial
encoding is free of information about the answer.

## How it works

[Source](../../../Rule30/QueueVetoBothSource.lean) verifies the table and cycles.
[Taps](../../../Rule30/QueueVetoBothTaps.lean) calibrates seven moving ranks
from one seed bit, using phases 94, 98, 57 and 29 in table order.
The ranks lie at distances 1, 3, 4, 6, 7, 9 and 15 from the rightmost
high. A common six-bit spacer `101000` precedes the calibrated seed.

[Clock](../../../Rule30/QueueVetoBothClock.lean) runs the compact
[Needle reader](../../penta/needle/README.md) through the six commands, including
the physical mask reads. Its unmodified second head date is 640 when
a is low and 1,280 when high. After seeing a low at tick 512, it adds
640 ticks to visits from 640 on. This is a complete number of cycles
for all seven ranks. The resulting physical dates remain strictly
ordered. This pause belongs only to the external simulation witness.
The row evolves autonomously.

[Wall](../../../Rule30/QueueVetoBothWall.lean),
[Transfer](../../../Rule30/QueueVetoBothTransfer.lean) and
[Movie](../../../Rule30/QueueVetoBothMovie.lean) show that remote edits can be
composed at a [Tidepool](../../flare/tidepool/README.md) receiver. It is prepared
from a blank reference independent of both inputs.
[Packed](../../../Rule30/QueueVetoBothPacked.lean) and
[Truth](../../../Rule30/QueueVetoBothTruth.lean) verify the actual source
trajectories by kernel reduction.

This is a finite experiment. The aperture and spacer were chosen by
offline search. There is one aperture and exactly two selected reads.
An unknown-time alarm for arbitrary tag computations remains open.

```sh
lake build Rule30.QueueVetoBothResult
make orbit_fast
python3 -m research queue_veto_both --full
python3 -m unittest discover -s tests -p test_queue_veto_both.py
```

The full native replay covers all 16 trajectories through tick 686,131.
Silence after the replay horizon follows from the proof.
