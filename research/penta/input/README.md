# A stationary alarm fed by a Tern signal

The receiver is an ordinary 26-site periodic Rule 30 background with one
input port. The alarm is the first appearance of **111111100** in the
history of site −7. The last zero is also the very first departure of
that cell from its normal 442-tick rhythm. There is no inspection of
the logical state of a tag system at the alarm.

The source and receiving rows are separate. This construction needs
an auxiliary transport layer and a port that can set a cell high.
[Fold](../fold/README.md) closes all the input and feedback schedules
using finite-state auxiliary wires. A standalone Rule 30 simulation
of those wires remains open.

## What the port does

Put bit `(x−90) mod 26` of `0x1ca53f4` at each site x, with bit zero
the least significant bit. There is no other initial receiver patch.
For the stationary version the port is site 179. Its unperturbed value
is zero at each multiple of 442. If the first high is admitted at
such a time s, the end of the first alarm is exactly **s + 1224**.

The guarantee is robust to later activity. The
[light cone proof](../../../Rule30/PentaInputCone.lean) requires the launch
row only through site 314. Starting 136 ticks later, every site from
179 eastward may be reassigned arbitrarily. A traveling signal has
already entered the lower region protected by the hidden tile
certificates. The [word proof](../../../Rule30/PentaInputWord.lean) covers
every intervening tick and excludes every earlier match. All these
claims apply to the actual Rule 30 cells, even if many more signals
arrive before the detector responds.

For a movable port at x = 179 + t, opportunities occur every 170 ticks.
At opportunity k, numbered from zero, the time is t = 170(k+1).
If k is the first high then the first alarm ends at 1224 + 1326(k+1).
[Plan.exact and Plan.time](../../../Rule30/PentaInputStream.lean) handle both
versions, including an infinite sequence of misses.

## Connecting a physical sample

At block b a [Tern](../tern/README.md) report is one cell at time
39b + 8, site −18b − 1. [Lab.ordinary](../../../Rule30/PentaInputLab.lean)
identifies all ordinary updates between input assignments on one
continuing source film. [Lab.raw](../../../Rule30/PentaInputTap.lean)
identifies that particular cell with the report. The blocks have the
form b = Tk + h for fixed T and h, where T is at least 10.

| External connection | Operation | First admission for a high at block b |
|---|---|---|
| [Line](../../../Rule30/PentaInputWire.lean) | Unit speed east, then hold at 179 | Round 57b + 188 up to the next multiple of 442, including equality |
| [Listen](../../../Rule30/PentaInputPulse.lean) | Unit speed east, then locally timed latch | Same time as Line |
| [Rail](../../../Rule30/PentaInputRail.lean) | Fixed shift register, then OR at 179 | 442(b+1) |

With Line, every admitted bit is a literal assignment. Listen and Rail
only set highs. With no high, the receiver continues its initial
periodic orbit forever.

[Listen.advance](../../../Rule30/PentaInputLatch.lean) uses one pending bit
and the latest 24 readings of site 179, initialized to zero. Shift
in the current bit, placing the most recent reading at bit zero. OR
the next wire bit into the pending bit. When the history equals
`0x1bafea`, OR the pending bit into the next ordinary value at
site 179 and clear pending. This signature is unique to the required
phase. The high itself also prevents reentry through the first 136
ticks. [Listen.exact](../../../Rule30/PentaInputArrival.lean) proves this
works for arbitrary arrival times and arbitrary later pulses. The
latch is auxiliary and has no date input.

[Rail](../../../Rule30/PentaInputRoute.lean) avoids storing a pending bit.
[One finite-state cue](../../../Rule30/PentaInputCue.lean) moves with the
source head and triggers copying at phase (h, 8). Number the wire
cells by their remaining distance n in ticks. A report enters at
n = 434 + 403b. Every tick moves all bits to the next lower index.
The wire uses at most 23 bits per site. It holds or moves east by
one site in each tick. Bit zero is presented to the OR port.
The alignment follows from

    (39b + 8) + (434 + 403b) = 442(b + 1).

## All-time guarantees

The common namespace is `Rule30.Penta.Slant.Difference.Input`.
The endpoints [Input](../../../Rule30/PentaInputResult.lean),
[Listen](../../../Rule30/PentaInputLocal.lean) and
[Rail](../../../Rule30/PentaInputRailEnd.lean) all include a theorem
`universal` for the fixed Tern board connected to the corresponding
receiver. The stationary word occurs exactly when the supplied
counter computation terminates. The `silent` theorems cover all
times. The `retry` theorems permit any erasures followed by eventual
reliability. This uses recurrence of the actual Tern report. Even
arbitrary erasures cannot introduce a false alarm. These endpoints
share Tern's explicit feedback assumption. Fold provides the
additional auxiliary hardware for that feedback.

## Replay

```sh
python -m research penta_input 0110
python -m research penta_input 0110 --moving
python -m research penta_input --incoming 903 904 905
python -m unittest discover -s tests -p test_penta_input.py -v
```

The first two alarm endings are 2108 and 3876. The irregular
arrivals are admitted at 1326 and the alarm ends at 2550.
`observe` uses the complete finite light cone and checks each
ordinary tick. The tests include adversarial pin changes from
tick 136 after launch.
