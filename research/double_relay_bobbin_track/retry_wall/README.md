# The hold date carries the reader's data

A single observer of an unmodified Rule 30 orbit starts at site 0.
It moves one cell east per tick and occasionally stays put for one
tick. At each such hold, the **current wall-clock date and one pending
trit** determine two future sample times. The observer reads its own
site at those two times. The readings determine a possible command
report, the next hold date and the next pending trit.

[Wall.fixed](../../../Rule30/DoubleRelayBobbinTrackRetryWallAlarm.lean) gives
one fixed eight-rule source for all compiled two-counter machines.
Empty reports occur arbitrarily late iff the machine halts. The
observer needs no predetermined movement calendar, table of ray
positions, reference orbit, initial input length or command number.

The clock and scheduling arithmetic are external. The construction
uses the low digits of a chosen future date as unbounded memory. A
physical implementation would need access to the exact elapsed time
and a timer for the next events, along with unbounded temporary
arithmetic. The trit alone cannot implement the observation. The
receiver changes its own motion and leaves the automaton untouched.

## Scheduling from the observed date

The [Seek receiver](../retry_rail_seek/README.md)
finds the next decision ray by a mismatch between two raw bits.
Here the observer chooses when to enter each ray, always moving east
except for the single hold that starts the next one.

Write P for the panel period, L for the longest appendant and C for
the observed date divided by P at the present hold. All holds are at
multiples of P. Treat tick 0 as the first appointment, with no pending
bit. For any integer z, let n(z) count the run of odd octal digits
starting at the low end. Define

```
D(z) = 2^(3 n(z) (1 + L) + 6)
T    = C mod D(C)
R    = D(C) · (floor(C / D(C)) + 1).
```

The [clock arithmetic](../../../Rule30/DoubleRelayBobbinTrackRetryWall.lean)
proves that n(T) = n(C). The digit bound from
[Single](../retry_sparse_single/README.md) leaves
room for the entire command word T and a terminating even digit.
High clock digits beyond this field do not affect the address.

Use T and the pending trit to get the same two relative offsets a and
b as in Seek. They depend on the fixed program. Read at `P R + a` and
`P R + b`. Feed the bits into the same local operation to get a
temporary updated word V, a new pending trit and a possible report.
Choose the next hold at P times the following number.

```
C′ = V + D(V) · (floor((C + 2 D(C)) / D(V)) + 1).
```

This puts C′ strictly beyond C + 2 D(C). The
[timing bounds](../../../Rule30/DoubleRelayBobbinTrackRetryWallRead.lean)
put the two samples strictly between the present and next holds.
When the next hold arrives, recover V directly as `C′ mod D(C′)`.
This also works on an unsuccessful comparison, which leaves T
and the pending trit unchanged.

[Wall.online and Wall.replay](../../../Rule30/DoubleRelayBobbinTrackRetryWallMotion.lean)
verify that this operation uses only the resulting single stream.
[Wall.only_pairs](../../../Rule30/DoubleRelayBobbinTrackRetryWallAlarm.lean)
allows arbitrary changes elsewhere in spacetime when both readings
at every original appointment agree. Both trajectory and reports stay
the same. The variable schedule is safe because each comparison on
an earlier ray agrees for **all** phases. At the decision ray the
first sample has the correct phase, and the second differs.
[Wall.projected](../../../Rule30/DoubleRelayBobbinTrackRetryWallRun.lean)
identifies the resulting word and trit at every hold with the Seek
state. The number of preceding holds appears only in the proof.

## One emitted bit changes the future path

[Wall.reception](../../../Rule30/DoubleRelayBobbinTrackRetryWallFlight.lean)
tracks each used decision cell from emission on the actual orbit until
the first physical contact. The test starts at the first generated
command, even though the initial input width is unknown.

For a decision strictly beyond the input boundary between low and
empty, flip the one late cell at emission. Earlier rays agree. At the
target ray **both** sampled bits invert, so the disagreement still
identifies the target. The [changed decision](../../../Rule30/DoubleRelayBobbinTrackRetryWallTurn.lean)
switches the reported outcome at exactly the same time. The word
update now adds the other stride, 3 or 7 times the command scale.
The next scheduled date changes because the booking function is
injective at a fixed starting date. At the earlier of the two
scheduled holds the observer positions differ by exactly one.
[Wall.toggle and Wall.diverged](../../../Rule30/DoubleRelayBobbinTrackRetryWallSplit.lean)
prove these effects. There is no claim about later synchronization
on the edited orbit.

Use the one rule appending 0 with initial word 1. It generates a low
and then runs out. The edit clears a high at tick 15936, site 15899.

| Item | Ordinary run | Single-site edit |
| --- | ---: | ---: |
| Start of decision ray 37 | 369102400 | 369102400 |
| First measurement | 385891904 | 385891904 |
| Second measurement | 385908288 | 385908288 |
| Pair | 10 | 01 |
| Report | empty | low |
| Next hold | 1073774144 | 1073757760 |
| Site at tick 1073757760 | 1073757723 | 1073757722 |

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryWallSplit
python3 -m research double_relay_bobbin_track_retry_wall
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_retry_wall.py'
```

The Python harness checks exact cycles of clipped ordinary Rule 30
rows before skipping periods. It tests a fresh controller at each
hold using the timestamp and trit. During replay the tests disable
the older movement calendar, ray-distance lookup and source simulator.
They independently check the first two full light cones and compare
all reports with the fixed-path reader.
