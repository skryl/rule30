# An eight-rule tape through exhaustion or indefinite recurrence

Fix `d ≥ 0` and any binary word `w` of length `3 × 2^d`. This
restricted eight-rule program retains every other letter in its
initial rounds. Only two letters survive into the decisive pair,
`w[0]` and `w[2^(d+1)]`, with positions counted from zero.
The second of these decides the outcome.

| Second letter | Source | Alarm at sites −13 through 11 |
| --- | --- | --- |
| 0 | Empty after `120 × 2^d + 8 × w[0]` commands | One hit at tick `476 + 168d` |
| 1 | Repeats the live pair `01` | Silent at every tick |

[Source evolution](../../../Rule30/TrackRideSource.lean) ·
[Exact command count](../../../Rule30/TrackRideCost.lean) ·
[Installation and all alarm times](../../../Rule30/TrackRideInstall.lean)

Every letter is free. The [layout](../../../Rule30/TrackRideLayout.lean)
routes the decisive letter to a dedicated pair of sites from the start.
Other letters occupy separate regions. One periodic left exterior of
length 101 and one blank right exterior serve every input. The fixed
detector compares 25 simultaneous bits with the low bit of
`0x106552f` at site −13. It needs no clock.

The [generation proof](../../../Rule30/TrackRideLate.lean) identifies
the entire binary tape at each pass through generation `2d + 6`, and
at every generation on live inputs. A [phase cell](../../../Rule30/TrackRidePhase.lean)
completes the [configuration and transition proof](../../../Rule30/TrackRideConfiguration.lean).
The observation map uses [scheduled positions](../../../Rule30/TrackRideRun.lean)
to describe those states. Separate [one-cell changes](../../../Rule30/TrackRideDrive.lean)
test whether a current high produces a later one.

This program shrinks to a bounded cycle or stops. Its layout reserves
space according to the input length. The result does not simulate the
[general compiler](../../../Rule30/DoubleRelayBobbinTrackFixed.lean).
An extension would have to create new storage for a growing queue and
route the alarm from the evolving queue without singling out a decisive
input position in advance.

```sh
lake build Rule30.TrackRideDrive
```
