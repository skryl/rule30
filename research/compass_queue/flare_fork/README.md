# A generated bit changes the next write

Use a single cyclic tag rule. Delete a low. On a high, delete it and
append `10`. Starting from `1`, the ordinary moving queue writes `10`,
then `010`, then alternates between the two indefinitely. **Changing
only the first newly written high gives a legal terminating branch
in the same parser.** That change removes both later physical highs.
Restoring the second one brings back the third.

One twelve-cell stationary detector reports the first two generated
highs separately, with no intervening or later false alarms. Its first
report precedes the second write. Its second report precedes the third
write.

## Installation and ordinary writes

Use the [Duet](../flare_retry_duet/README.md) period-137 plate at
negative sites, then `0xe0aa9c7f2a` on sites 0 through 41. Put
`0x23f73dc5ba1` at 42 through 83 and blanks above. Both fields are
least significant bit first. For the other input clear only site 76.
Both have the same literal `10` header starting at 83.

| Command | Tick on input one | Logical queue | High just generated |
| ---: | ---: | --- | ---: |
| 0 | 0 | 1 | |
| 1 | 136 | 10 | 202 |
| 2 | 664 | 010 | 726 |
| 3 | 760 | 10 | |
| 4 | 2872 | 010 | 2930 |
| 5 | 3256 | 10 | |

The [tap positions](../../../Rule30/CompassQueueFlareForkTap.lean) are offsets
34, 24, 22, 20, 19 and 16 from ray 42 at ranks one through six.
Ray r at tick t occupies site r+t. The first generated `10` occurs
literally at sites 202 and 200. At that time the next two rails
read `01` at 198 and 197. At 664 they contain the new `10` at
726 and 725, behind the previous zero at 728. At 760 the most
recent high is a real head at 822. The zero input empties at tick 24.

## A legal alternative

In one diagnostic run clear only the high at tick 136, site 202. The
unchanged moving reader now accepts exactly `00` at command 1, with a
unique six-strobe move. It accepts exactly `0` at command 2 at tick
184, with a unique twelve-strobe move. At tick 280 the only parse is
empty at command 3, with no legal move. Each strobe lasts eight
Rule 30 ticks. At tick 664 the three cells that would have displayed
`010` read `000`.

The reason is a gap in the [comparison bands](../fast/README.md).
In the moving frame, the ordinary row at tick 136 and its reference
at tick 104 differ at precisely rays 66 and 42 **among rays at least
42**. Removing the first generated high repairs ray 66. The remaining
highest discrepancy at 42 lies strictly between taps 12 and 13.
Rightmost disagreement persists under Rule 30 in this frame.

The [generic lemma](../../../Rule30/CompassQueueFlareFork.lean) transfers every
parse fitting above the discrepancy. [Binary.shallow](../../../Rule30/CompassQueueBinaryEdge.lean)
rules out every deeper candidate, even one with an unexpectedly long
tape. The three alternative configurations need depths 8, 10 and 12.
The [branch proof](../../../Rule30/CompassQueueFlareForkBranch.lean) uses the
same installed clock, calibration age, header and comparison rules as
the unedited orbit. Tick 104 is a reference value, with no physical
rewind or clock reset.

## One fixed detector, two reports

Watch `011101101101` in increasing order at sites 266 through 277 on
every tick, starting at zero. A switch means flipping just the stated
cell at its indicated tick on a separate diagnostic copy.

| Input one | (136, 202) | (664, 726) | (2872, 2930) | All detector ticks |
| --- | ---: | ---: | ---: | --- |
| No switch | 1 | 1 | 1 | 444 and 2627 |
| First switch | 0 | 0 | 0 | None |
| Second switch | 1 | 0 | 0 | 444 |
| Both switches | 0 | 1 | 1 | 2627 |

The restoration experiment changes the second bit from zero back to
one after suppressing the first. It restores the second report at
exactly its original time and the later bit at 2930. On input zero
**all four switch combinations are silent forever**, even when a
diagnostic forges both highs. The switches are interventions only.
The second switch establishes a physical response, with no claim
that it restarts a valid program after exhaustion.

[Scan](../../../Rule30/CompassQueueFlareForkScan.lean) uses the entire growing
packed half-line from site −10 and verifies all ticks before 3168.
The protected plate excludes every later match. [Result](../../../Rule30/CompassQueueFlareForkResult.lean)
connects these checks to actual tap values, the two ordinary inputs
and all diagnostic runs. The moving reader still authenticates variable
durations externally. The stationary word recognizes two specific
writes. It does not recognize later writes on arbitrary tapes.

```sh
lake build Rule30.CompassQueueFlareForkResult
python -m research compass_queue_flare_fork
python -m unittest discover -s tests -p 'test_compass_queue_flare_fork.py'
```

The [replay](compass_queue_flare_fork.py) checks through tick 3304,
including all 137 rotations of the final plate.
