# A single surviving pulse per run suffices

The [pair receiver](../seven_wheel/README.md)
on the literal [Edge](../latch_edge/README.md) clock
looks for a high at phase 4 followed by a high at phase 0, modulo
seven. Split its input highs into three roles.

| Phase | Effect before the alarm |
|---|---|
| 4 | Wait for a second high |
| 0 | Finish if waiting, otherwise stay idle |
| 1, 2, 3, 5 or 6 | Reset to idle |

Lows do nothing. A run consists of successive highs with the same
role. A reset run may contain several different phases. Within each
run, allow any number of deletions and duplicates as long as **at
least one high survives** and different runs stay in order. Even an
entire command's worth of copies can be lost.

[Wheel.exactSubset](../../../Rule30/DoubleRelayBobbinTrackSevenWheelThin.lean)
proves the deletion result. Between a 4 and a 0 there is a match if
no reset intervenes. Each indispensable reset has a surviving
representative. [Runs.exact](../../../Rule30/DoubleRelayBobbinTrackSevenWheelRuns.lean)
also permits many-to-one correspondence and duplication. The theorem
applies to any two distinct target residues. A single missing reset
between 4 and 0 can give a false positive. The
[deletion example](../latch_edge_erase/README.md)
proves that this can happen arbitrarily late on live programs.

## Real copies with independent phase choices

Each command i has any finite number N(i) of
[physical retries](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastFlex.lean).
The counts can grow without bound and shrink again.
Allocate 143 consecutive candidate retries for each requested copy.
Exactly one gives the chosen Flare phase. The Flare phase mod 143
and the receiver phase mod 7 are independent. Each selected sample
lies strictly east of the preceding one and contains the true head.
The selection uses external timing and tap arithmetic.

For a copy sampled at tick t and site x, use arrival date

    t + 2,097,151 + 7,340,032 c x

for a fixed nonnegative integer c. Taking c = 10 gives the time per
site of the [individual Courier hop](../../track_chime/courier/README.md).
[Return](../../../Rule30/DoubleRelayBobbinTrackSevenWheelReturn.lean)
proves that the arrivals preserve the high order and phase.
[Wheel.robust](../../../Rule30/DoubleRelayBobbinTrackSevenWheelFlex.lean)
specializes this to all compiled two-counter programs. Its online
sufficient condition protects the first high of each run. The more
general `observed` allows any representative.

**The source-to-receiver connection is still conditional.** The
one-column receiver requires exactly the selected high dates while
enabled. These results do not construct a sequence of launches on
its orbit.

## Replay

Use payload `001` through command 1,600 with 1 + (17i mod 23)
copies for command i. The script bounds all possible arrival dates
in each 143-choice window without guessing any tap distance. The
numbers count delivered highs. The index refers to the original
high stream, starting at zero.

| Input | All copies | One per high | First per run | First confirmation in all three |
|---|---:|---:|---:|---|
| `00000000000` | 870 | 73 | 59 | high 47 |
| `00000000001` | 884 | 75 | 50 | none in this prefix |

The finite regression also exhausts all deletion masks for sequences
of up to five highs drawn from 0, 4 and two different reset phases.

```sh
lake build Rule30.DoubleRelayBobbinTrackSevenWheelFlex
python3 -m research double_relay_bobbin_track_seven_wheel_flex
python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_seven_wheel_flex
```
