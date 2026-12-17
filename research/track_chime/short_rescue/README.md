# A missed clock beat can advance the next loss

Both [Short](../short/README.md) clocks actually break. The first
loss lies inside the second loss's past light cone exactly on a high
command. On a low it lies outside. Each command also has arbitrarily
many copies on the **same Rule 30 orbit**. A listener can miss any
finite number of first or second stations independently and still
measure the actual command.

This is a statement about live pulses and an external observer.
The listener changes position, compares durations and advances the
schedule. There is no fixed-site halt alarm here.

## The two dates

For a given command let T be its first epoch and Q its half-period.
The first station listens from T at site T−1. The second listens from
T+35Q at site T+35Q−1. Each applies the same six-sample vertical test.
Two unknown durations A and B depend on the row and command index with
`5 ≤ A < B ≤ 2Q + 6`.

| Live head | First clock loss | Second clock loss |
| --- | --- | --- |
| High | T + A | T + 35Q + B |
| Low | T + B | T + 35Q + A |

In the nonerasing interpreter the visit number T/Q is 3 modulo 4 on
a high and 2 modulo 4 on a low. Adding 35 interchanges an odd visit
and one divisible by two but not four. The first changing rays are
two consecutive taps. The deeper of these takes strictly longer to
reach the vertical detector.

The stations are 35Q cells apart. On a high the first loss occurs
more than 35Q ticks before the second. On a low it occurs fewer than
35Q ticks before it. Both tests finish in their own windows even
without knowing the tap coordinates.

## An intervention at the first measured event

Run a separate diagnostic copy. Flip only the final cell of the
first forbidden six-bit word **when the first detector reports**.
This location and time can be chosen from the first trace alone.
The edit's leading difference travels one cell east per tick. It
cannot change earlier observations of the second clock.

* On a high, the second clock now breaks at age A instead of B.
* On a low, the second clock already broke at age A before any
  influence from the edit could arrive.

The edit verifies causal dependence. It plays no role in the ordinary
unmodified run or the theorem about recovering missed observations.

## Retrying

Both visits repeat with a shift of 140Q ticks and 140Q sites per
retry. This preserves the two ranks and the phases modulo 35.
The second station can be from a later copy than the first. Spatial
separation and elapsed time both gain exactly the same displacement,
so the causal comparison survives.

The online algorithm carries one cumulative retry count. It can
increase that count before either visit and never decreases it.
[Short.repeated](../../../Rule30/TrackChimeShortRescue.lean) permits any two
sequences of finite counts of omitted first and second observations.
There is no bound common to all commands. With those omissions the
three-high test remains equivalent to halting of the encoded
two-counter machine. Physical destruction of the common medium is
outside the omission model.

## Direct checks

```sh
make orbit_fast
python -m research track_chime_short_rescue
python -m unittest discover -s tests -p test_track_chime_short_rescue.py
```

The compact [Quiet replay](../short/track_chime_short.py) uses a different
binary schedule. It checks these clock losses directly. The two-rank
formula above uses the full interpreter's three-bit slots.

| Input and command | Missed first, second | First age | Second age | Edited second age |
| --- | --- | ---: | ---: | ---: |
| X0, 0 | 3, 7 | 7 | 9 | 7 |
| X1, 0 | 3, 7 | 13 | 6 | 6 |
| X0, generated 10 | 0, 0 | 32 | 34 | 32 |
| X1, generated 10 | 0, 0 | 32 | 28 | 28 |

## Proof map

[Consecutive ranks](../../../Rule30/TrackChimeShortRanks.lean) ·
[Both first losses](../../../Rule30/TrackChimeShortLoss.lean) ·
[Single-cell intervention](../../../Rule30/TrackChimeShortInterrupt.lean) ·
[Causal comparison](../../../Rule30/TrackChimeShortCausal.lean) ·
[Ordered retries](../../../Rule30/TrackChimeShortRetry.lean) ·
[Arbitrary omissions](../../../Rule30/TrackChimeShortRescue.lean)
