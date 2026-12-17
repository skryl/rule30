# Catching a repeating halt with an intermittent listener

A [nonerasing eight-rule interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean)
continues running after the simulated two-counter program halts. At that
point it eventually cycles through the same 40 **binary commands** forever.
The timing-only listener can arrive late, with empty memory, at any
command. It can even disconnect completely between attempts.

* Wait for a command pulse. Reset the [timer and history](../clock/README.md).
* Keep the next 60 consecutive gaps, or stop as soon as the listener fires.
* If you heard nothing, discard the history. Try again later.

For every compiled input, one successful attempt proves that the program
halts. If it halts, **every sufficiently late attempt succeeds**.
Attempts can be arbitrarily far apart as long as their starting command
numbers are unbounded. An unsuccessful finite attempt says nothing
about future halting.

This is a statement about a stream of genuine command dates. The external
Walker still provides the pulses, using the moving Rule 30 read schedule.
Timing varies from command to command. A lost pulse *within* an attempt
corrupts the next gap. We have no physical wire yet carrying these pulses
from the queue to a stationary listener.

## Why 61 pulses

Index the first command of the settled loop by 0.
The actual high heads occur at offsets 0, 10, 20 and 34.
A gap gets a mark when its duration modulo 7 is in {0, 1, 2, 4}.
On this loop the first three highs give three marks, ten gaps apart.
Any such triple requires three real highs. The only possible start
in the settled loop is 0 modulo 40.

| Join offset | First full triple of gap indices | Confirming pulse | Gaps needed |
| ---: | --- | ---: | ---: |
| 0 | 0, 10, 20 | 21 | 21 |
| 1 | 40, 50, 60 | 61 | 60 |
| 39 | 40, 50, 60 | 61 | 22 |

The last mark becomes known when the following pulse arrives.
The worst case uses 60 gaps, hence 61 pulses. The bound is sharp
for this reset-and-test listener.

## Replay a short example

The usual [Track](../../double_relay_bobbin_track/overview/README.md) table changes in two places.
Phase 4 appends `0000·Y(0)` and phase 5 appends `Y(P)·0000·Y(0)` on a
high. This preserves a live word for the alarm. The tiny payload `010`
illustrates the mechanism. It has a different size and purpose from the
fixed universal-source interpreter.

```sh
python -m research track_clock_repeat --word 00000 --start 201
python -m research track_clock_repeat --word 00100 --start 201
```

At command 200 the first example is at the singleton seed. Resetting
at 201 delays recognition to pulse 261. In the second example the
complete tape and phase return to the initial state after 184 commands
with no repeating halt signal. The source state repeats. The physical
command dates keep spreading out.

[TrackClockRepeat.lean](../../../Rule30/TrackClockRepeat.lean) proves
`repeatResult` for the fixed Script interpreter, `lateStart` for any
initial pulse, `intermittent` for any unbounded schedule of listening
blocks and `sharp` for the worst-case offset. The input hypothesis
for the general results is `Latch.Emitter`. The
[compiler proof](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean) supplies
this for every source program and initial configuration. Arbitrary
handwritten words need not satisfy it.
