# A command and its clock on the same moving ray

[Gauge Split](../gauge_split/README.md) reads two marks, then
compares groups of marks. **A single diagonal streak can read all
three commands and recognize every tick of the command clock.**
A write can use just one more streak clock and one saved delay.
The next station can be located by comparing two rows eight
returns apart.

[Lean proves the result](../../../Rule30/TrackChimeFrostFlightGaugeFlatResult.lean)
for arbitrary cyclic tag tables and for the fixed two-counter
interpreter. The reader is external. It still selects intervals,
buffers observations, searches for depths and copies an unbounded
delay. The same raw breaks occur on inputs that never halt.

## Which streaks count?

Use the [Ribbon](../ribbon/README.md) installer and its reference
edge e. A ray of depth d visits site e+t−d at tick t. Set
L = floor((d−1)/2). At the selected arm tick s, read that ray
through tick s+L inclusive.

| Raw streak | Command |
| --- | --- |
| All zeros | One |
| All ones | Zero |
| Any change | Empty |

On **any** Rule 30 row a ray stays constant across L updates
exactly when all 2L sites immediately to its east are low at the
start. In the moving frame a bit changes iff one of the next two
bits is high. Iterating this test gives the [whole interval](../../../Rule30/TrackChimeFrostFlightGaugeFlatRay.lean).
On Ribbon, depths one and two coincide, covering the one omitted
bit for even d ≥ 4.

At mark r ≥ 1, the [streak starts](../../../Rule30/TrackChimeFrostFlightGaugeFlatClock.lean)
are therefore exactly the multiples of 2ʳ. No streak lasts one
more tick. At station i, mark r = 3i+1, this recognizes the
entire Q clock of Gauge Split. Event dates refer to the **start**
of the streak. They are confirmed L ticks later. The streaks do
not overlap. The reader can use buffered samples for dates that
passed during confirmation.

## Finding and following the stations

[Start](../../../Rule30/TrackChimeFrostFlightGaugeFlatStation.lean) at the
nearest positive-depth high at tick 2, depth 3. Seven more streak
starts on that ray give the next discovery date. Scan for the
nearest high again. This process identifies the most recent
station by any arm date. It need not store a list of stations.

The active station may trail the most recent one. The first arm
is four ticks after site zero first changes. A zero advances by
15 active streaks, a one by 16, after any write. Compare the
positive depths in the rows at the start of that count and at
the eighth return. The first differing depth is precisely the
next active station. The eight-return shift flips that mark and
leaves every shallower depth alone, at **every** phase.

## Appending a word

When the selected word has nonzero octal code K, use the most
recent station at arm time. Measure how long ago its last fully
observed streak ended. Count 4K further streaks on this one ray
and [repeat that delay](../../../Rule30/TrackChimeFrostFlightGaugeFlatDelay.lean)
after the last one ends. Then begin the active count above.
The delay is less than one period of this ray. Its size grows
without a fixed bound. This method replaces a stored profile of
moving marks but does not establish lower total memory usage.
In particular the depth comparison still requires two prefixes.

## Raw replay

```sh
python -m research track_chime_gauge_flat 1 --rules 0
python -m unittest discover -s tests -p test_track_chime_gauge_flat.py -v
```

The replay samples one ordinary orbit, using the accelerated
runner when available. The controller reads a finite cache and
reports a sample limit separately from empty. For this example
the write uses the same ray and copies a one-tick delay.

| Arm | Depth | Streak | Command |
| ---: | ---: | --- | --- |
| 8 | 3 | 00 | One |
| 80 | 7 | 1111 | Zero |
| 320 | 16 | 01010101 | Empty |

The final change is physical. Its interpretation as halt still
requires the [walk](../../../Rule30/TrackChimeFrostFlightGaugeFlatWalk.lean)
that chose this time and ray.
