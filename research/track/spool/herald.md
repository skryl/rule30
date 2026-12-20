# A halt signal before the queue drains

[Two-read theorem](../../../Rule30/TrackSpoolHeraldTwo.lean) ·
[Lead bound](../../../Rule30/TrackSpoolHeraldEarly.lean) ·
[Four-state alternative](../../../Rule30/TrackSpoolHeraldFixed.lean) ·
[Local replay](herald.py)

Prefix one copy of the program word P to the compiled input before
X encoding. This is legal padding. All eight appendants stay the
same. Number the actual cyclic-tag pops from zero. A two-counter
program halts exactly when the following three conditions hold
at some pop i.

* The phase is 2, so i modulo 8 is 2.
* The popped bit is 1.
* The bit popped 18 commands later is also 1.

This test ignores the intervening bits. It needs a pop clock.
A gap of 18 pops can take a variable number of Rule 30 ticks.
The test alone does not tell a stationary receiver when to sample.

## Why a hit is early

On each live operation, the prefixed program block puts at least
one whole copy of itself back at the front. The first selected
letter in it is high. On the stop lane it is low and all selected
letters are zero. On the final low turn, the last Y record and
first two X records then meet as follows.

    Y0 suffix   X1        X0 begins
    1000000000  01000000  1
    ↑            ↑        ↑
    0           11       18

The table reads each X letter in eight pops. The middle record
above marks the first arriving X letter. On a live high turn
both leading letters are X1, so the pulse at offset 18 would be
a tick too early. [The alignment argument](../../../Rule30/TrackSpoolHeraldPair.lean)
rules out false pairs elsewhere on an infinite computation.

On every halting input there is a witness with at least
**7,516,192,778** bits left in the queue. This is a lower bound at
one witness. The earlier [three-high test](../../../Rule30/DoubleRelayBobbinTrackThree.lean)
needs no phase and gives a witness near exhaustion. The new result
locates the decision within the stopping controller operation.

If only active instruction numbers are available, an alternative
[four-state monitor](../../../Rule30/TrackSpoolHeraldWatch.lean)
ignores zero pops. Three consecutive active instructions from
the sets {2,3,6,7}, {4,5}, {4} trigger its permanent report.

## Small literal check

```sh
python3 -m research.track.spool.herald
python3 -m unittest tests.python.track.test_track_spool_herald
lake build Rule30.TrackSpoolHeraldTwo
```

The miniature replay uses the payload `1000` to reproduce the local
boundary calculation. It runs the eight rules one bit at a time.
The two examples agree on the first 18 bits and then diverge.
The universal claim uses the full payload and the Lean proof.

On the [one-command board](../../../Rule30/TrackSpoolHeraldDisplay.lean)
a stationary receiver reports whether the supplied strip is all
zero. In this version, the incoming length already encodes the
stop lane. [Forecast](forecast.md) uses the original unprefixed
input and distinguishes two equal widths by testing the next
control letter instead.
