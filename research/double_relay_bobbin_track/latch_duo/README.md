# A latch test using two successive high pulses

The [Edge compiler](../latch_edge/README.md) preserves
a final one on every selected sweep of each nonhalting run. With this
invariant and the padding below, the receiver needs the elapsed time
modulo seven between two successive Walker highs. The same pair occurs
arbitrarily late after halting.

| Walker installation | Accept a gap congruent to | If the delay is known, require these two residues before adding the delay |
| --- | --- | --- |
| Prepared Queue | 5 | 1, 6 |
| [Literal seed](../../track/origin/README.md) | 3 | 4, 0 |

The gap test tolerates an unknown common transport delay and an arbitrary
start time. Reset at the first high seen. At each subsequent high, check
the gap residue and reset again. Count the interval modulo seven with a
seven-state timer plus an initial waiting state.

[The general result](../../../Rule30/DoubleRelayBobbinTrackLatchDuoResult.lean)
assumes an `Emitter`, a payload length congruent to three modulo seven
and the final marker invariant `¬H → Edge.Last P v`. The
[Script application](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeScript.lean)
supplies these hypotheses for compiled inputs. The external Walker
samples every command on a Rule 30 orbit. Deliver every high and suppress
the lows. The constant-size timer is only the receiver. Generating the
Walker observations still takes growing resources.

## From the original commands to the new table

For a high at command i, insert 16 zeros **before** it when i mod 4
is 0 or 1. Otherwise insert 8 zeros **after** it. Keep each low
unchanged. Apply this rule starting at 0 to the initial queue and to
each appendant. The initial length is now 24 bits per letter, with the
one at zero-based offset 16 or 17.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Appendant length | 20 | 20 | 24 | 24 | 20 | 16 × payload length + 20 | 0 | 0 |
| Octal body mod 7 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0 |

The [table calculation](../../../Rule30/DoubleRelayBobbinTrackLatchDuoTable.lean)
gives the panel period as 2 raised to 384 times the payload length plus
476. Script's fixed payload has 12,885,098,495 bits. All eight appendants
together contain 206,161,576,048 bits.

[The correspondence](../../../Rule30/DoubleRelayBobbinTrackLatchDuoStep.lean)
tracks the whole evolving queue, including newly appended bits.
`rank i` gives the boundary before any inserted zeros for i.
`pos i` gives the position of the original command. Both are congruent
to i modulo eight. The [read proof](../../../Rule30/DoubleRelayBobbinTrackLatchDuoRead.lean)
shows that exactly the retained highs produce pulses. Consecutive
original highs i and j now have separation

```
G = j − i + post(i) + pre(j).
```

For octal body B and the weight row above, the change in B modulo seven
is `1 + weight[i mod 8] + 3(G − 1)`. The read residues at a command
are `5 + 4B` on the prepared Queue and `5 + B` on the literal seed.
Both gap tests therefore require a change of three in B. Among
[legal gaps](../../../Rule30/DoubleRelayBobbinTrackLatchDuoGap.lean), this
forces i mod 8 = 4 and j − i = 14. Such a gap consumes the last zero
of a selected sweep by [Edge.required](../../../Rule30/DoubleRelayBobbinTrackLatchEdge.lean).
The marker rules this out on nonhalting executions.

The original 40-command terminal cycle stretches to 88 commands.
The four high positions move to 16, 26, 60 and 74. Their residues are
1, 0, 1, 6 on the prepared Queue and 4, 2, 4, 0 on the literal seed.
Positions 60 and 74 give the accepting pair. The actual time gaps grow.

## Small replay and failure cases

```sh
python3 -m research double_relay_bobbin_track_latch_duo --word 00000000000 --literal --delay 16
python3 -m research double_relay_bobbin_track_latch_duo --word 00000000001
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_duo.py'
```

The [verified pair](../../../Rule30/DoubleRelayBobbinTrackLatchDuoPair.lean)
uses payload 001 and inputs differing only in the final letter. All
zeros drain to the singleton at sweep four. The other input reaches
the selected word 000001 at sweep one and regenerates it forever.
Through command 1600 the all-zero run passes the gap test at high
indices 28, 37, 47, 51, 55, 59, 63, 67 and 71, counting from zero.
The calibrated test first passes at 47. The live run passes neither.
The replay calculates exact dates from octal Queue bodies without
iterating through the astronomical elapsed Rule 30 tick counts.

The tests include two counterexamples to omitting hypotheses.

* Delete just high 1 from the live run. Highs 0 and 2 now look adjacent
  and satisfy both tests.
* Keep every high but use the arbitrary input 0010001000100000001000100
  with the same payload. It violates the final marker condition. Both
  tests fire at high 63. At command 3624 the state belongs to the same
  312-command live cycle as the second verified input.

For a test on the original latch family using three consecutive highs,
see [Span](../latch_span/README.md).
