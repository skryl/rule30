# Two ticks of advance warning on one Wicket cell

[Timing](../../../Rule30/TrackFrontSignalPhase.lean) ·
[Equivalence](../../../Rule30/TrackFrontSignalResult.lean) ·
[Information bound](../../../Rule30/TrackFrontSignalLimit.lean) ·
[Diagnostic](../../../Rule30/TrackFrontSignalVeto.lean)

Watch the fourth [Wicket](../../coupler/wicket/README.md) cell at site `a+3`
on every ordinary tick, starting at zero. Take any ready gate with
that cell initially high. Both of the following consecutive temporal
words give an exact signal. Read them in chronological order.

| Word | First completion when the first low visit is at tick T |
|---|---:|
| 101001 | T − 2 |
| 10010 | T − 1 |

Neither occurs if every visit is high. The receiver needs no phase or
count of visits. The two words and the [western heartbeat break](../front_alarm/README.md)
agree on whether a report ever occurs. This is a prediction of the
gate's next release. A separate construction must still make the
gate respond to an arbitrary computation and keep it quiet on a
nonhalting one.

## How to exclude a false signal

Start a round on a high visit. Number its samples from 0 to 11,
including the next visit. Samples 0, 3 and 4 are high. Samples 5
and 7 are low. There are two cases.

* If the next visit is high, samples 8 and 9 agree. A high sample
  at 9 also forces a high at 10.
* If the next visit is low, samples 6 through 11 read `100100`.

[A kernel check](../../../Rule30/TrackFrontSignal.lean) covers every possible
nine-cell word at tick 6 compatible with the earlier Wicket masks.
[Bar](../../../Rule30/TrackFrontSignalBar.lean) transfers the result to any
round before release. Checking the eleven possible starting phases
of each proposed word excludes matches across a join as well as
earlier matches inside the final round.

## Why two ticks is the best uniform lead on this cell

Use the standard western Flare with phase 2 at a. Write one of the
following words in increasing site order, low bit first, and zeros
beyond.

| Initial integer | Fourth cell at ticks 0 through 11 | First low visit |
|---|---|---:|
| 0x25a | 111110100100 | 11 |
| 0x24a | 111110100001 | 22 |

Only site `a+4` differs initially. The first nine samples agree.
[Lean proves](../../../Rule30/TrackFrontSignalLimit.lean) that no predicate on
those nine samples can decide the first round correctly on every
eligible input. This bound concerns the date of the release. Both
examples eventually release. The second date is a native replay.
The [eleven-site spatial test](../../coupler/lead/README.md) sees more information.

On a separate diagnostic copy, replace the final zero of the first
`10010` by a one. The next visit then restores a ready `0101` at
the same site with its entire western half. It may release later.
The ordinary detector performs no edit.

```sh
lake build Rule30.TrackFrontSignalVeto
python3 -m unittest discover -s tests -p test_track_front_signal.py
```
