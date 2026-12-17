# The second packet catches a waiting receiver

The [eastern receiver](../bell110_east/README.md) has a six-tick
window. A literal **11001** on sites 8 through 12 at any of those times
guarantees an alarm by the next deadline. A passing word can miss the
window entirely. A later copy on the same Rule 30 history can still work.

## Two passes on one orbit

Start with the common western tape, eight blank contact cells, a one at
site −1, and `1001` on sites 0 through 3 followed by zeros. No external
commands or edits are used.

| Tick | Observation |
| --- | --- |
| 10,047 | The first `11001` is one tick early. |
| 10,055 | The sampled triple `100` leaves the receiver waiting. |
| 10,079 | The contact regenerates. |
| 20,130 | The second `11001` is inside the next window. |
| 20,134 | The sampled triple `101` clears the enable. |
| 20,141 | The physical gate byte is 48. |
| 20,158 | The contact at −1 is low. |
| 21,479 | The 19-cell spatial alarm appears. The 13-tick vertical alarm starts simultaneously. |

On a separate copy, changing only site 8 of the second packet turns the
second sampled triple into `010`. The gate byte becomes 176, the contact
stays high, and the alarms remain absent through 21,479. The simulator
samples each packet immediately before any optional edit.

```sh
python -m research forward_loom_braid_bell110_retry
python -m research forward_loom_braid_bell110_retry --cancel
python -m research forward_loom_braid_bell110_retry --idle
python -m unittest discover -s tests -p test_forward_loom_braid_bell110_retry.py
```

## The formal timing guarantee

Write P = 10,079 and T = Pk + 10,055. Each of the following conditions
is sufficient to produce the first alarm by P(k+1) + 1,321.

| Word | Physical sites | Accepted ticks, inclusive |
| --- | --- | --- |
| `0110` | 9–12 | T−1 through T |
| `101` | 8–10 | T−2 through T |
| `11001` | 8–12 | T−7 through T−2 |

[Escort](../../../Rule30/ForwardLoomBraidBell110EastEscort.lean) proves the glider
fixes eleven cells at T−10. [Aperture](../../../Rule30/ForwardLoomBraidBell110EastAperture.lean)
checks all 32,768 continuations of the necessary cone in parallel.
[Catch](../../../Rule30/ForwardLoomBraidBell110EastCatch.lean) connects this to the
actual row and both all-tick alarm tests.

Suppose `11001` returns to sites 8 through 12 every P+d ticks, with d
between 1 and 6 inclusive. Each copy moves d ticks later relative to the
next window. It cannot skip over all six accepted ticks. For example, the
two copies above are spaced P+4 ticks apart. [Train](../../../Rule30/ForwardLoomBraidBell110EastTrain.lean)
proves that starting any number of ticks early suffices if the final
packet has made up that difference. Even with unknown initial alignment,
10,079 consecutive copies suffice. This is conditional on the actual
physical packets. We have no construction of such a long train.

## An idle control

Keep the same program and raise **only site −5** initially. For every
eastern half-line, the delayed glider now closes the aperture, the gate
byte is 24 and the contact regenerates `00001000` on sites −9 through −2
every lap. [Quiet](../../../Rule30/ForwardLoomBraidBell110EastQuiet.lean) proves
both alarms remain absent at every tick forever.

This is a distinct receiver state. A source that keeps the listening
state quiet while running, and emits the accepted traffic on halting,
remains open. The two raw packets above have equal contents. Their equality
alone does not show one generated the other.
