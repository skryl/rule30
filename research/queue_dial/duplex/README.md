# A generated Track vote with two independent input bits

The [Duplex theorem](../../../Rule30/QueueDialDuplexResult.lean) gives a
stationary Rule 30 alarm for a family of eight-phase Track programs
with arbitrarily many commands before the decision. Every positive
trial reads a genuine generated warning. The two negative branches
run forever and stay silent at the station. The receiver is
[FuseTrack](../../queue_veto/fuse_track/README.md), with a single input cell.
It has no separate circuit comparing the input words.

Use the fixed payload `00110`. For any `m ≥ 0`, take a word of length
`17 · 2^m` whose every `2^m`-th letter, beginning with the first, gives

```
0010001000 a 000 b 00
```

All intervening letters are unrestricted. A passive observer watches
only cell zero, starting at tick zero. Its first vertical `010` signals
a halt.

| a | b | Command j | Actual future | Station |
|---|---|---|---|---|
| 0 | 0 | Low on a longer tape | Four-sweep cycle | Silent forever |
| 0 | 1 | High on `1000000000` | Empty at j + 10 | Reports |
| 1 | 0 | High on `1000000000` | Empty at j + 10 | Reports |
| 1 | 1 | Low on a longer tape | Two-sweep cycle | Silent forever |

[Core](../../../Rule30/QueueDialDuplexCore.lean) checks both cycles and the
common drain. [Grid](../../../Rule30/QueueDialDuplexGrid.lean) removes the
arbitrary filler through genuine sweeps. For input length n the
rank is `j = 40n + 566`. The [source proof](../../../Rule30/QueueDialDuplexVote.lean)
puts the earlier phase-two warning at j − 20 on both positives.
It appends a record. Two subsequent generated high commands lead
to the sampled phase-six warning. The entire input was consumed long
before j.

## One trial with additive timing

Let E be the ordinary initial binary age of the X-encoded tape.
The [calendar](../../../Rule30/QueueDialDuplexCalendar.lean) gives the trial
time T in ordinary Rule 30 ticks by multiplying the table period by

```
2052 · 2^j + a · 2^(j+1) + b · 2^(j+1) − E
```

Each input independently adds one tap stride. The initializer uses
this closed expression, with no forward queue execution, equality
test or supplied outcome. The schedule depends on the input.
The port at `19 + 104 T` has the same western background and eleven
eastern zeroes in every trial. Its single middle cell carries the
vote. A high reaches the station at `209 T + 43`. A low places a
permanent shield.

[Port](../../../Rule30/QueueDialDuplexPort.lean) proves the bit is exactly
the raw voltage of command j sampled `2^j` strobes after launch.
On a positive trial this happens at the genuine time. On a negative
trial the installed opportunity comes earlier by an integer number
of complete tap periods. At both dates the entire moving ray and
all sites to its east agree, even after any further ordinary delay.
This agreement does not authenticate the full earlier row. The
negative trials are early projections.

[Switch](../../../Rule30/QueueDialDuplexSwitch.lean) checks separate diagnostic
interventions. Clearing just the high suppresses all reports. Setting
just the low produces the first report at the normal positive date.
The autonomous runs have no such interventions.

## Limits and checks

The proof uses a known candidate rank and a special affine timing
identity. The two-variable family has no general compiler for arbitrary
programs. A self-timed sender for an unrestricted launch remains open.

```sh
lake build Rule30.QueueDialDuplexResult
python3 -m research queue_dial_duplex
python3 -m unittest discover -s tests -p test_queue_dial_duplex.py
```

Python checks the source and period offsets independently. The native
replay tests the local receiver and the one-bit changes with a shortened
flight from site 19. Lean covers the full construction.
