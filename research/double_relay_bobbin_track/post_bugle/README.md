# One vertical word detects every admitted gate

An ordinary Rule 30 orbit brings the five-cell gate `0110b` back to
sites 160 through 164 forever. Check one fixed **5,242-tick word**
at −884, sliding it one tick at a time starting at zero. The matching
starts are exactly the visits that admit the live bit, with the offsets
below. No arming, phase estimate, dates, wait counts or instruction
stream enter the detector. The 21-sample [Apex Beacon](../../tag_relay_apex/beacon/README.md)
gives exactly the same starts.

## A silent branch and a recurring branch

Use the same KEEP instruction forever. Admit high only, with no wait.
The two inputs have identical ultimately periodic exteriors and differ
only at site 164. Input zero gives **no matches ever**. Input one gives
a match starting exactly at ticks `53183 + 138628 n`. These dates
name window starts. The final sample is 5,241 ticks later.

There is also a test of the generated data. At any return, complement
only site 164. A silent run starts reporting forever. A live run stops
reporting. Every candidate starting before the edit has the same
result as before, **including windows that end after the edit**.
The receiver continues to slide uninterrupted.

## Variable gaps controlled by a gate

One order has a wait count w, an optional toggle and two independent
admission flags. The next physical visit follows after
`138628 + 17982 w` ticks. The update is `b XOR toggle`. If the
admission flag for the current value is on, a match starts at

| Value at site 164 | Start after the visit |
| --- | ---: |
| 1 | 53183 |
| 0 | `87427 + 17982 w` |

There are no other starts, including near the boundaries between
instructions. As in [Tocsin](../post_tocsin/README.md),
the gate value selects a physical date, while the launch intervals
are programmed. Bugle removes the two intermediate courier hops.
This lets the rolling word test work throughout the entire orbit.

Admit both and toggle at every visit. Alternate zero waits with
`f(n)` waits, for any sequence f. The gaps between consecutive
matches occur in pairs of lengths **104384** and
**172872 + 17982 f(n)**. The initial gate chooses which comes first.
Taking `f(n)=n` gives a fixed short gap followed by arbitrarily long
gaps. The `Next` predicate excludes **every** intervening candidate.

The western preparation supports arbitrary infinite orders. It needs
no bit value. Any ultimately periodic sequence of orders gives a
finite encoding with the same exteriors for both possible inputs.
The unbounded-gap example uses an unrestricted western half-row.
The result concerns one circulating bit, with wait counts and admission
flags supplied in advance. Generating those orders from an evolving,
unbounded queue remains open.

## Why the detector is exact

The [gate](../../../Rule30/TrackChimeGate.lean) launches phase 10 or 4 in 482
ticks. Select the first four turns using the high admission flag, then
repeat turn 15 exactly w times. The last four turns use low admission
and the update flag. The final turn lands 160 sites east of an ordinary
return.

| Choice | Turns | Incoming 5 |
| --- | --- | --- |
| Admit high | 5, 1, 0, 4 | On high at the fourth turn |
| Suppress high | 5, 0, 4, 1 | Never |
| Admit low and KEEP | 6, 1, 3, 15 | On low at the second turn |
| Admit low and TOGGLE | 6, 2, 3, 14 | On low at the second turn |
| Suppress low and KEEP | 0, 11, 5, 9 | Never |
| Suppress low and TOGGLE | 1, 7, 4, 13 | Never |

The first group takes 67,628 ticks and ends at phases 14 and 15.
Turn 15 preserves these labels. The last group takes 70,518 ticks
and restores the five-cell port. The two groups expose phase 5 only
on the stated input. The [Frame proof](../../../Rule30/DoubleRelayBobbinTrackPostBugleFrame.lean)
absorbs both the extra landing distance and the following 482 gate
ticks into the gap protected by the next launch's blank interval.
The same blank interval rules out candidates starting before the
first launch. At an edit the first 1,048 sensor samples are unchanged
by locality, long enough to preserve the blank interval.

## Verification

Lean modules share the prefix `Rule30/DoubleRelayBobbinTrackPostBugle`
and namespace `Rule30.DoubleRelay.Bobbin.Track.Post.Bugle`.

| Files | Main results |
| --- | --- |
| Road, Return, Loop, Period | `visit`, `support`, `execute`, `actual`, `one`, `common` |
| Frame, Pass, Read, Detector | `within`, `detect`, `sensor`, `literal` |
| Edit, Alarm | `crossed`, `kept`, `changed`, `off`, `on`, `ignite`, `silence`, `late`, `periodic` |
| Gap | `adjacent`, `pulseTrain`, `programmed`, `unbounded`, `finiteAgenda` |

```sh
lake build Rule30.DoubleRelayBobbinTrackPostBugleAlarm Rule30.DoubleRelayBobbinTrackPostBugleGap
make orbit_fast preload_fast
python3 -B -m research double_relay_bobbin_track_post_bugle
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_bugle.py
```

The example records every tick of site −884 on a single orbit, plus
each physical gate. It retains 6,286 extra western sites so all
windows whose starts precede the fourth gate are complete. With waits
0, 1, 0 and a low input, 647 candidates pass the first seven bits
and none pass the full test. Changing the second gate at tick 138628
gives exactly two matching starts at 191811 and 348421.
