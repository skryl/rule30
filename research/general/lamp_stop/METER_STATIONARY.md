# Arithmetic on a signal returning to site zero

Place any number of 856-site records east of the stationary
[receiver](METER_BEACON.md). Each record has two operand bits, one
of three arithmetic controls, and a separate one-cell request pin.
The receiver examines one column from startup. It needs no stage
counter, position, travel time or predicted answer.

* With **all pins inactive**, neither output word ever occurs, for
  every choice of operand and instruction streams.
* If the nearest active pin is at index m, a true carry enters digit
  m, then passes through m − 1 down to 0. Farther records cannot
  override that choice. The first eight-tick word at site zero gives
  the generated final carry.
* A single generated pixel can affect all remaining digits. A
  diagnostic change there can shift the response by an arbitrarily
  large amount.

The [board](../../../Rule30/LampStopMeterStationary.lean) supports
infinite streams. Finite prefixes with one fixed default record
repeated to the east give finite changes on fixed periodic backgrounds.
The nearest request is specified by the input. This proves a way for
a signal to perform arithmetic as it returns. It does not yet provide
a self-generated halt request from an unbounded computation.

## The returning calculation

Slot k occupies sites `21 + 856k` through `876 + 856k`. Its
[800-ray digit](../../bobbin/relay/TWENTY_THREE_METER.md) is followed
in increasing site order by a 56-ray switch. The request pin is
`831 + 856k`. A high means dormant. Clearing only that one cell
activates the slot. The replay accepts `1` for a requested slot.

Each digit adds its two operands and the current carry. The high bit
becomes the next carry. The low bit changes the duration of the pulse
train. In a full-adder stage the charge is 45 pulses plus the following
signed correction.

| Control | Correction when sum bit is 0 | Correction when sum bit is 1 |
| --- | ---: | ---: |
| `+` | 0 | +1 |
| `.` | 0 | 0 |
| `-` | 0 | −1 |

Each dormant switch adds three more pulses, retaining both the data
bit and the accumulated lag. A minus sign advances the front when
the sum bit is high. It has no zero test or saturation in this mode.

For N total pulses and final carry c, the
[first output word](../../../Rule30/LampStopMeterStationaryRun.lean)
ends at tick `42 + 30N + 10c`. Its chronological values at site zero
are `01001001` for zero or `11010100` for one. An external reader
can infer N from that tick. The carry word itself is local and
unscheduled. The proof of [permanent silence](../../../Rule30/LampStopMeterStationaryRead.lean)
uses a separate comparison for each finite light cone. A release
outside that cone can only report later.

## One generated bit and every following operation

When the wave has accumulated i pulses at switch k, site
`876 + 856k + 12i + 4` at tick `12i + 6` holds the complement of
the incoming carry. The [tap proof](../../../Rule30/LampStopMeterTap.lean)
compares a diagnostic change of that one raw cell against the
ordinary unmodified trajectory. The altered carry reaches every
later arithmetic operation through normal Rule 30 steps. The
[measurement](../../../Rule30/LampStopMeterTapReport.lean) covers
every tick from startup through the changed answer.

An explicit [unbounded family](../../../Rule30/LampStopMeterTapSpan.lean)
uses `10+` at all slots. Starting with one, each digit keeps the carry
high and adds zero to the 45-pulse base. Changing the tap at any
k below m instead makes every remaining digit add one pulse.
The final carry goes low and the first word arrives exactly
`30(k + 1) − 10` ticks later. The
[general intervention](../../../Rule30/LampStopMeterTapArithmetic.lean)
also applies to arbitrary mixed digits.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.meter_stationary --requests 0001 10+ 10+ 10+ 10+
python3 -m research.general.lamp_stop.meter_stationary --requests 0001 10+ 10+ 10+ 10+ --change 2
python3 -m unittest tests.python.general.test_lamp_stop_meter_stationary
lake build Rule30.LampStopMeterTapSpan
```

In this example the ordinary first word ends at tick 5722. Changing
the generated cell at site 3132 after tick 546 gives a first word
ending at tick 5802. The [replay](meter_stationary.py) checks every
tick at site zero and also samples the successive carry contacts.
