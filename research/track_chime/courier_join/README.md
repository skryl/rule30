# A westbound first sample can start the recurring Trio receiver

The [moving relay](../courier/README.md) can hand a **single raw
bit** to [Trio](../trio/README.md) and start the regular
three-phase test. Everything after initialization runs on one Rule 30
orbit. The detector covers the flight as well as every later tick.
The relay supplies only the first sample. Later observations are real
gate readings, with no theorem yet identifying them with Track output.

## One orbit

Fix a distance k ≥ 0, a bit b and any eastern tail. Install the
[launch row](../../../Rule30/TrackChimeCourierJoin.lean) with its port at
160 + k. Switching b changes just the one site 164 + k.

* Each westbound hop takes 73,400,320 ticks. The same instruction works
  on every hop and for both bits. The finite western preparation depends
  on the number of hops.
* At tick 73,400,320 k the five cells at 160 through 164 read 0110b.
  The program now processes the focused input of an initially empty
  phase-26 block. Its ignored first subslot has been omitted.
* After another 482 ticks the ordinary gate label at zero is 10 for a low
  and 4 for a high. At E = 73,400,320 k + 1,036,004 the regular recurring
  program has taken over. It holds stage 0 or 1 respectively and is ready
  to process phase 13. Every later subslot takes 1,048,576 ticks.

The [stream proof](../../../Rule30/TrackChimeCourierRead.lean) identifies these
states with the original four-state Trio test. Its first event is b.
From then on the test reads the live contact for each block, choosing
the first subslot in stage 2 and the second otherwise. Bits in ignored
slots have no effect. The phase of block n is (26 + 2²¹ n) modulo 35.

## One fixed detector

The [alarm](../../../Rule30/TrackChimeCourierRetry.lean) uses 383 samples
of the column at −884. At time t + 5 the four-sample check from the
[drift argument](../../../Rule30/TrackChimeCourierDrift.lean) must find a
violation of the in-flight relation. At time t + 5,387,607,418,616,635
the regular 379-sample Trio word must match. Both offsets are fixed.

The guard passes at every subslot boundary after takeover. Deep
in flight it cannot pass. The fixed delay ensures the second test
always belongs to the recurring receiver whenever the guard passes.
For **all** k, b and eastern tails the alarm occurs at some t iff the
actual event stream contains three consecutive highs at phases
26, 23, 26. After latching it repeats at E + 1,048,576 m for every
sufficiently large m.

## Why simultaneous delivery is still open

[One fixed bit rules out a tempting splice](../../../Rule30/TrackChimeCourierOverlap.lean).
At each aligned date 1,048,576 m + 12,572, a running Trio receiver has
a zero at site 155. A full Courier launch one hop away at the same
date requires a one there. Those are offsets −5 and −6 of the
same gate patch. Every longer aligned itinerary also passes one hop
away. This contradiction holds for the repeated relay as well as a
finite itinerary with any terminal program.

The handoff works by changing the program after the last hop. It
does not overlay the flight on an already running Trio. Other signal
encodings, schedules or shorter local launch requirements are still
possible. Neither a supply of later controlled samples nor an
autonomous source dispatch has been established.

## Reproduce

```sh
lake build Rule30.TrackChimeCourierRetry Rule30.TrackChimeCourierAlarm
make orbit_fast preload_fast
python -m research track_chime_courier_join
TRACK_CHIME_JOIN_FULL=1 python -m unittest discover -s tests -p test_track_chime_courier_join.py
```

For speed the raw replay omits the 391 padding groups in its hop.
It checks the full handoff and the next gate. At tick 1,100,364 the
two runs reach labels 4 and 12 respectively. Their next gate returns
13 and 12. Lean covers the padded timing, the arbitrarily long
future and the full detector interval.
