# One vertical clock for Queue and the two-counter Watch machine

For an application to actual empty tape, see
[the Spark clock](../../forward_loom/spark_short/README.md).

Keep looking at **site 2**, whatever the input width. The two-counter
[Watch receiver](../../double_relay/watch_beat/README.md) also works on the
[Cable tag construction](../oscillator/README.md). Until the
first failure the vertical bits, in time order, are

~~~text
01111011111 01111011111 01111011111 …
~~~

A missed high is a 1 becoming a 0 relative to eleven ticks earlier.
The first such event is also the first consecutive pair of zeros.
The head that supplies the signal **moves**. The observed column
**stays put**. No signal travels back and forth to find the observer.

## Which clocks look identical?

Let T be the configured release tick. For every promised Tide input,
including arbitrarily long ones, the compact tag installation and the
two-counter machine have the following property.

* On a negative input the whole column equals the column of **any**
  nonhalting Watch input forever. The tag program keeps writing.
* On a positive input the column agrees through the first missing
  high, inclusive, with Watch on **X = 0, Y = T−14**. The claim ends
  at this event. It places no requirement on the damaged clock later.

The counter input in this comparison is a reference execution. No
counter machine participates in a tag run. [Common](../../../Rule30/WatchHeadCanalNearCommon.lean)
proves both comparisons and the equivalence of perpetual oscillation
with absence of a source mark for this tag encoding. Running the
clock a finite time cannot certify perpetual oscillation.

## Moving the transmitter closer

Use N = 10 + 8T − 11 floor((2T+2)/3), the [nearest compatible
key](../../../Rule30/DoubleRelayWatchColumn.lean) on the phase-zero western
background. Move the earlier installation west by
S = 143 floor((2T+2)/3) cells. Keep the observer where it was.

[Every moving tap](../../../Rule30/WatchHeadCanalNearClock.lean), program bit
and Queue launch is translated along with the initialization. The
same input at the same release tick reaches pin 29 + 13N.
The [finite patch](../../../Rule30/WatchHeadCanalNearCode.lean) starts at
site 9 as before and is exactly S cells shorter. The number of
ticks until a positive break falls by exactly 2S.

| Observation on a positive run | Time |
| --- | ---: |
| Three sites 1 through 3 first show 000 | T + 53 + 26N |
| Site 2 misses its high | T + 54 + 26N |
| Sites −2 through 1 first show 0011 | T + 55 + 26N |

[Result](../../../Rule30/WatchHeadCanalNearResult.lean) applies the actual
two-counter detector to the source simulation. The first break time
recovers T by the [Watch inverse](../../double_relay/watch_beat/README.md), adding
14 to the inferred Y. Every input at this capacity shares T, so this
inversion does not recover the tag word. [Veto](../../../Rule30/WatchHeadCanalNearVeto.lean)
shows that flipping only the marked head in a separate execution
restores the exact clock phase forever. The same is true for a flip
of the traveling bit on any tick up to release.

The transmitter still prepares a single candidate from the neutral
prefix and remaining length. This result shortens the receiver
and verifies its transfer. The unscheduled first mark of an arbitrary
tag program is still open.

## Literal comparison

With the toy sender from Cable, T = 120. The pin moves from 12,639
to 1,199. The positive break moves from tick 25,394 to 2,514.
The replay compares site 2 to a separately initialized Watch machine
on X = 0 or 1 and Y = 106. Every tick is read. The short sender
tests the receiver mechanism. The unbounded family uses the actual
moving Queue tap in Lean.

~~~sh
make orbit_fast
python3 -m research watch_head_canal_near 0x583d
python3 -m research watch_head_canal_near 0x583c
python3 -m research watch_head_canal_near 0x583d --flip 4
python3 -m unittest discover -s tests -p test_watch_head_canal_near.py
lake build Rule30.WatchHeadCanalNearCommon
~~~
