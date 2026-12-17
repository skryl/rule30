# Eleven transmissions on one Bobbin input

The [two-bank board](../bobbin_two/README.md) for `010000` produces ten
copies that miss and one that trips the gate. Every copy begins
after the moving FIFO reads empty. Flipping one cell at that read
leaves the ten misses in place and erases the successful copy.
The first site-2 disagreement then comes 66 ticks later.

This is an unedited physical retry on a **restricted family** and two
separate causal tests. Universality and a general Bobbin sender
remain open. The board installer only sets the write position and
one-hot residue banks. Its layout was selected for a finite table
of answers, with a delayed positive sought for this input.

## What the two records do

Let a = 9 + 13n with n any natural number. The X0 input `010000`
sets the residue-1 pin at a + 40. The Y0 input `001000` sets the
residue-2 pin at a + 48 instead. These are the only two changes
to the initial row. Both build a new entrance at a + 13 at tick 29.
The first seven visits at the lower entrance neither open its gate
nor seal it. Y0 protects the upper receiver at tick 38, stays quiet
forever and never has a packet at that receiver.

On X0 the source writes a fresh residue 3, then consumes it. The
ordinary tag system has no data left after 12 commands. The final
three commands consume trailing zeros. The [moving FIFO](../bobbin/README.md)
tracks only ones and the next write position.

| Command count | Write position | FIFO | Moving launch | Probed cell |
| ---: | ---: | --- | ---: | --- |
| 0 | 1 | 1 | 0 | |
| 2 | 1 | 3 | 129 | a + 179 reads 0 |
| 9 | 2 | empty | 265 | a + 315 reads 1 |

Those cells use moving tap 7, at a + 50 + t. Interpreting them
requires external time and frame calibration. At these same two
ticks the Y0 control also reads 0 and 1, even though they are
not its launch dates. Neither individual bit is a halt flag.

## Watch the receiver

The upper gate opens at tick 49. Its accepted phase is 9 relative
to tick 29 modulo 11. A physical packet begins with `111101` at
a + 21 through a + 26. The next tick is its completion.

| Completion phase | Absolute completion ticks | Effect |
| --- | --- | --- |
| 7 | 355, 399, 443, 520, 652, 883, 949, 1004, 1048, 1136 | Ten misses |
| 9 | 1292 | First upper pulse |

The lower entrance receives the pulse 26 ticks later. At site 2
the first `00` ends at 1348 + 26n, when an expected high is missing.
This observation alone suffices. A stationary detector has no
access to the moving reads or packet times.

[Eleven.wire](../../../Rule30/FlareBobbinElevenWire.lean) proves the
[physical wire interface](../../../Rule30/ForwardLoomBobbinRelay.lean) for
every raw tape with the X0 FIFO and every live two-bank FIFO.
[Eleven.single](../../../Rule30/FlareBobbinElevenWire.lean) specializes it to
the two records. The other 60 exhausting two-bank FIFOs already
have a fixed alarm but this theorem makes no retry claim for them.

## Causal diagnostics

Each intervention toggles one bit once, then lets Rule 30 continue.

| Intervention | Packet completions through 1292 | First missing high at site 2 |
| --- | --- | ---: |
| None | All eleven | 1348 + 26n |
| Generated cell at 129 | First seven, then 1092 and 1268 | 1535 + 26n |
| Empty cell at 265 | Exactly the first ten | 1414 + 26n |

The generated-cell edit excludes every parse with head 3 at
the original generated visit. Either edit excludes every empty
parse at the original terminal visit. Both also change the physical
receiver's response. These edits test causal influence, with **no**
claim of a valid replacement computation. The alarm still comes
later on each edited trajectory. This does not establish that
generic source exhaustion initiates a transmission.

## Verify

```sh
python -m research flare_bobbin_eleven --station 0
python -m unittest discover -s tests -p test_flare_bobbin_eleven.py
lake build Rule30.FlareBobbinElevenClock
```

* [Moving visits and positions](../../../Rule30/FlareBobbinElevenVisit.lean)
* [Complete packet schedule](../../../Rule30/FlareBobbinElevenPacket.lean)
* [Moving parse vetoes](../../../Rule30/FlareBobbinElevenVeto.lean)
* [Altered packet schedules](../../../Rule30/FlareBobbinElevenTests.lean)
* [Exact first clock breaks after each edit](../../../Rule30/FlareBobbinElevenClock.lean)
