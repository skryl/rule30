# A stationary word for a second-generation mark

For one eight-phase cyclic tag program and the inputs
`(00000100)^n abc`, the following fixed detector is exact. Test it
at sites −7 through 26 on every ordinary Rule 30 tick.

~~~text
1111111000100011100001100011000101
~~~

The first mark can be arbitrarily late. It consumes a one written
while processing another generated one. Changing only c can send the
same second-generation one to an unmarked command that starts
unbounded growth instead. The detector stays silent forever on that
branch.

[Watch.correct](../../../Rule30/HiddenTileCascadeAlarm.lean) proves the
equivalence for every n ≥ 0 and all eight choices of a, b and c.
[Watch.verdict](../../../Rule30/HiddenTileCascadeAlarm.lean) quantifies over
all physical ticks.

| Final input bits | Marked source steps | Detector ticks |
| --- | --- | --- |
| 010 | 16n+6 only | 68(n+2)+32 only |
| 011 | none, tape grows without bound | none |
| All others | none, tape empties | none |

This is a restricted event detector. The encoder knows the only
possible reporting time from input length and prepares a timing stripe
for that tick. The proof matches selected intermediate cells and
the final event. It gives no step-by-step physical representation of
an unbounded queue. Unknown-time recognition for a general cyclic tag
program remains open.

## Two passes of the cyclic tag machine

The [source](../../../Rule30/HiddenTileProgram.lean) uses the ordinary CTS
transition. Number phases and steps from zero. Phase 6 is marked
when it reads a one. Empty tape is silent.

| Phase | Appendant on a one |
| --- | --- |
| 0 | 0 |
| 1 | 100 |
| 2 | 0 |
| 3 | 1 |
| 4 | empty |
| 5 | 01000000 |
| 6 | empty |
| 7 | 0000000100000001 |

Each initial block makes the phase-5 write. After n such writes the
machine reads a, b, c. It next consumes n generated eight-bit blocks
starting at phase 3. Their ones fall at phase 4 and append nothing.
The remaining tape is `0^a (100)^b 0^c`, again at phase 3, where
the exponents are zero or one.

At step 16n+3 the generated head controls a phase-3 write. Its
value d is (NOT a) AND b, counting an absent head as zero. When d is
one, the tape starts as `100` or `1000`. That step makes it `001`
or `0001`. The fresh one reaches the head alone at phase 6+c.
For c = 1 it starts an infinite sequence of unmarked growth cycles.
[Script.fresh](../../../Rule30/HiddenTileGenerated.lean) proves the write and
its later singleton. [Script.unbounded](../../../Rule30/HiddenTileGenerated.lean)
proves tape length 8(k+2) after k growth cycles. The classification
also covers every intervening command.

## Installation and physical readings

Let m = n+2 and T = 68m. The finite patch has 282m+184 cells starting
at −4(T+32)−8. The tails have periods 2 and 26. An active [half-adder
and cascade](../adder/README.md) start thirty sites east of their
standalone locations. The [timing patch](../overview/README.md) depends
only on m. The source execution is never used by the encoder.

[Watch.inputs](../../../Rule30/HiddenTileCascadeAlarm.lean) proves that these
three pairs are the only data-dependent sites. Each is 10 for zero
and 01 for one.

| Label | Initial sites |
| --- | --- |
| a | 10m+20, 10m+21 |
| b | −68m+20, −68m+21 |
| c | −68m−6, −68m−5 |

The [coupling](../../../Rule30/HiddenTileCascadeAlarm.lean) relates three
successive physical outputs to source observations.

| Tick | Site | Source observation |
| --- | --- | --- |
| T+11 | 31 | The tape length after 8n+2 steps is even |
| T+23 | 28 | The generated head at step 16n+3 is one |
| T+32 | 26 | The command at step 16n+6 is marked |

The first reading is XOR(a,b). The second is d. The last is d AND
(NOT c). The [window](../../../Rule30/HiddenTileWindow.lean) keeps the
lower patch independent of all three labels. The [timing proof](../../../Rule30/HiddenTileClock.lean)
makes the seven leading ones unique to T+32. On the positive branch
the [intervening cells](../../../Rule30/HiddenTileReport.lean) have their idle
values. This certifies one contiguous word with no clock supplied
to the detector.

Two separate diagnostic runs test physical dependence.

* [Watch.sumVerdict](../../../Rule30/HiddenTileIntervention.lean) replaces only
  site 31 at T+11 by s. The same detector can report only 21 ticks
  later and does so exactly for 010 with s = 1. Clearing the generated
  sum suppresses the report.
* [Watch.enable](../../../Rule30/HiddenTileDiagnostic.lean) sets only site 28
  at T+23 to one. Now the detector reports exactly nine ticks later
  if c = 0 and is silent forever if c = 1. This enables reports
  on the previously silent inputs 000, 100 and 110.

Neither edit occurs in the ordinary trajectory.

## Replay

~~~sh
lake build Rule30.HiddenTileDiagnostic
make orbit_fast
python3 -m unittest discover -s tests -p test_hidden_tile_watch.py
python3 -m research hidden_tile_watch --blocks 3 --scalar
python3 -m research hidden_tile_watch --blocks 100 --extra 1024
~~~

The [runner](hidden_tile_watch.py) compares the source and full
Rule 30 cones. The scalar option also compares the stationary windows
against unpacked three-neighbor updates. At n = 100 all eight AVX-512
runs were checked through tick 7,992. Input 010 gave the only mark at
step 1,606 and the only detector hit at tick 6,968. The source run
on 011 reached 112 bits after twelve growth cycles. The Lean result
has no cutoff.
