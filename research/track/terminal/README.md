# A four-high halt test that includes internal Queue searches

[TrackTerminal.four](../../../Rule30/TrackTerminalResult.lean) applies to every
two-counter program and starting configuration compiled to the fixed
eight-phase [Latch](../../double_relay_bobbin_track/latch/README.md). Use the same
[Queue](../../compass_queue/overview/README.md) encoding, zero tails and unedited Rule 30
orbit. Listen to **every data tap of every pop**, including searches
for the far end during an append.

Slide a 29-bit window over those answers. Report if the four bits at
offsets **0, 1, 27, 28** are all high. Ignore the other 25 bits.
Reports occur exactly in the halting case, and then arbitrarily late.
The listener may start at any answer, even halfway through a pop.
It receives no command dates, addresses, phase labels or boundaries.

With one empty flag per pop instead,
[TrackTerminal.flags](../../../Rule30/TrackTerminalResult.lean) gives the
simpler test of two high flags separated by thirteen other replies.

The external moving reader still schedules the observations. The
window is over successive answers. Those answers can be very far
apart in ordinary ticks, and they can come from different physical
sites. No detector at a fixed site of Rule 30 has been constructed.

## Exactly which samples are supplied

At a pop, use the established first return of a clear moving band.
Read tap j+1. If it is high, wait for the prescribed next clearance
and also read tap j+2. Emit these bits in order.

| Result of the pop | Raw answers | Empty flag |
|---|:---:|:---:|
| High head | 0 | 0 |
| Low head | 10 | 0 |
| Empty | 11 | 1 |

[TrackTerminal.raw](../../../Rule30/TrackTerminalPop.lean) proves the raw
codes directly against the two measured cells. For a high head that
selects a nonempty appendant, emit all answers while finding the end,
including the last empty test. A low head or an empty appendant
does not start an end search. Band comparisons, table lookups and
other timing observations are outside this stream.

The [event](../../../Rule30/TrackTerminalEvent.lean) and
[stream](../../../Rule30/TrackTerminalReader.lean) equivalences verify that
the resulting sequence is exactly the annotated sequence of the
source. The original reader still locates commands, remembers the
survivor band for restoration, and carries out unbounded waits.
The finite listener has none of that information.

## What two internal empty observations tell us

A single empty observation can occur on a nonhalting run. In fact
every nonempty write produces one. But between two successive such
markers the nonempty replies reproduce **the entire queue just after
the earlier write**, in order. Ordinary commands consume an initial
segment without appending. The next writing command and its end
search expose the rest.
[TrackTerminal.between](../../../Rule30/TrackTerminalIntervals.lean) proves
this identity for arbitrary cyclic tag programs.

On the universal latch, every nonhalting run has at least two highs
at every command, each followed by at least five lows. Hence the
length before any write is at least twelve. A positive write consumes
one bit and appends at least eight, leaving at least nineteen.
The corresponding raw answers occupy at least 35 positions because
a high uses one sample and every low uses two.

Only an empty code can begin adjacent high replies. A pair may
also start at the *second* bit of an empty code when the next answer
begins high. [TrackTerminal.safe](../../../Rule30/TrackTerminalSafety.lean)
allows this one-bit displacement. Two such pairs 27 samples apart
cannot come from a nonhalting run. In the flag view the same
argument rules out markers at distance 14.

## The recurring witness

When the program halts, the source ultimately returns to the phase-zero
tape `10000000` every 40 commands. In that cycle the four nonempty
writes occur at the following command offsets.

| Command | Phase | Queue before write | Length after write |
|---:|---:|:---|---:|
| 0 | 0 | 10000000 | 19 |
| 10 | 2 | 1000000000 | 17 |
| 20 | 4 | 10000000 | 19 |
| 34 | 2 | 100000 | 13 |

The last row leaves `0000010000000`. Between the corresponding empty
markers the raw sequence is five copies of `10`, one `0`, then seven
copies of `10`. The two markers begin 27 samples apart.
[TrackTerminal.cycle and exact_sample](../../../Rule30/TrackTerminalCycle.lean)
verify the whole block and this particular window. A period has
72 flags or 140 raw data bits. Relative to entry into the cycle,
the flag witness starts at offset 66 and the raw witness at offset
128. Both cross the cycle boundary. They are guaranteed occurrences,
with no assumption that a particular report is the first.

## Replay

```sh
python3 -m research track_terminal
python3 -m unittest tests.python.track.test_track_terminal
lake build Rule30.TrackTerminalResult
```

The small latch with payload `010` on inputs `00000` and `00100`
produces 36 internal empty observations on **each** side in the first
400 commands. Only the first input reports. Its first raw window
starts at answer 1,571. The second input returns to its complete
source state every 184 commands.

The command-line replay uses the literal source. The tests also
check physical data-tap answers on the tiny one-rule table appending
`1`, comparing all sampled cells to a separate Rule 30 evolution.
The universal program is covered by the Lean theorems.
