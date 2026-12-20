# A second calculation at the same physical site

Site zero now gives two different answers on one Rule 30 run.
It first computes **D = A OR B**. It later reports **E = D AND C**.
The same orbit carries E forward as a 17-tick choice in the arrival
of the third relay pulse. A separate one-cell experiment verifies
that the first report controls both the second answer and that
later arrival.

## Physical sequence

All inputs and the background are set at tick zero. As in the
[pivot](REFIRE.md), A occupies just site 13 and B just site −133.
C selects a 298-cell segment at sites −544 through −247.
The two C words differ at 74 sites, including site −400 where
one can read C directly. All 74 positions depend only on C.
There are zeros from site 44 eastward. Cells west of −544 may be
chosen freely for the receiver.

| Tick | Place | Observation |
| --- | --- | --- |
| 69 + 17A | Ray −78 | First relay passage |
| 155 | Site 0 | D = A OR B |
| 222 + 17D | Ray −246 | Second relay passage |
| 375 | Site 0 | E = D AND C |
| 495 + 17E | Ray −544 | Third relay passage |

A ray j is site j + t at tick t. A passage has the usual relay
pattern and the two-cell idle clock at the ray first breaks nine
ticks later. Thus the last break is at tick 504 or 521. Both
possibilities include a break. Neither signals halting.

C waits in a period-17 segment. The [storage proof](../../../Rule30/HiddenFollowRefireStored.lean)
checks that the entire 298-cell word at the second passage is the
same for both arrival times at a given C. This leaves the incident
pulse to supply the other operand.

## What the two readings control

For each input, repeat the experiment while assigning only site zero
at tick 155 to d. In all 16 cases the later site-zero reading
equals d AND C. The second arrival becomes 222 + 17d and the
third becomes 495 + 17(d AND C). This includes trials reversing
the first computed OR. The original computation uses ordinary
Rule 30 throughout.

The timing alone cannot establish a causal role for the second
site-zero report. On input 001 the reading at tick 375 is zero.
Force just that cell high at tick 375 and the third pulse
**still arrives at 495**. Reversing the earlier reading at tick
155 instead changes the third arrival to 512. The
[proof](../../../Rule30/HiddenFollowRefireStation.lean)
includes both the positive control test and this counterexample.

If the western continuation is an ordinary relay tape at phase 49,
the third pulse keeps reading it every 68 ticks. All three input
segments are set in advance. This experiment shows two uses of
the same physical site and a third timing decision. Proving an
unbounded sequence of such decisions requires control of the
wave entering every later segment.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_station 0 0 1
python -m research.hidden_tile.follow.hidden_tile_follow_station 0 0 1 --flip 155
python -m research.hidden_tile.follow.hidden_tile_follow_station 0 0 1 --flip 375
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_station.py'
```

The replay samples the full light cones of the two readings and
all three pair traces. The intervention happens after sampling the
specified tick. The [Lean checks](../../../Rule30/HiddenFollowRefireStationCheck.lean)
also verify membership in the relay at each arrival.

The [period-34 command field](PHASE.md) supports a fresh input
comparison and a timing decision at every record, for arbitrary lengths.
