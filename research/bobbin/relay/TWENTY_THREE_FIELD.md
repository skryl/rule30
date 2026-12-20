# Two independent input streams on a literal adder

Every bit of either operand selects its own raw field on the initial
row. One input field can change without altering any other input field.
One additional bit supplies the incoming carry. A single Rule 30 orbit
adds every finite prefix of the streams. The carry is a generated
one-cell signal that affects the next stage, and the mechanism works
indefinitely.

This is a serial adder with finite control. Its two operand streams
are installed at the start. Reading the answer means sampling specified
positions in spacetime. No observer needs to supply a computed carry.
This result does not establish reusable unbounded memory, a fixed
halt detector or universality.

The [counter extension](TWENTY_THREE_METER.md) uses a different
final field to accumulate live sums and test underflow on a fixed
sampling schedule.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_field 1111001011001111 0011101010110001
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_field 11 01 --period-a 1 --period-b 0 --extra 8
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_field.py'
```

Operands and periodic extensions are written in conventional binary
order. The low digit of each part enters first. The fast replay uses
`orbit_fast` when it is available. No inverse preparation or evaluation
of the carry chain enters the row encoder.

## Reading one stage

Ray n occupies ordinary site t − n at tick t. At stage j, put
`n = 16 + 660j` and `t = 444j`. Use the ray coordinates in this table
for the input and convert to sites by subtracting them from the tick.

| Event | Tick | Ray |
| --- | ---: | ---: |
| Initial operand a | 0 | n + 160 |
| Initial operand b | 0 | n + 261 |
| Carry into the stage | t + 6 | n − 1 |
| Sum | t + 351 | n + 507 |
| Inverted carry to next stage | t + 426 | n + 621 |
| Carry into next stage | t + 450 | n + 659 |

At tick t the entire continuous suffix beginning with ray n is the
unchanged raw sequence of all unprocessed records. The initial carry
is one independent pin on ray 9. In particular it contributes to the
next stage even when the two input streams are identical across two
runs.

A transfer test in a separate orbit flips just the inverted carry at
tick t + 426. Eighteen ticks later the next marker encodes the opposite
bit and every unread record is in exactly the same state. The sum
has already appeared by then. A run of digit pairs (1,0) propagates
this change to arbitrarily late sums.

## Four traveling marker states

The [twenty-ray adder](TWENTY_THREE_RIPPLE.md) revealed a stable
twelve-tick boundary waveform. Two literal records preserve that
same waveform. A occupies 14 rays with word `0x3e28`. B occupies
20 rays with word `0xf8ba8`. Both begin at the low bit.

The following markers are chronological traces of two adjacent
boundary rays. A digit 2 means the last ray is high, a digit 1
means only its predecessor is high and 0 means both are low.
The first 14-ray record alone rotates the markers through
0 → 1 → 2 → 3 → 0, with zero elapsed periods on the first transition
and one on the other three.

| State | Marker | Incoming carry | Partial value | Full value |
| --- | --- | ---: | ---: | ---: |
| 0 | `12202122` | | | 0 |
| 1 | `200212200020` | 1 | 2 | 3 |
| 2 | `20020201222` | 0 | 0 | 1 |
| 3 | `202121212` | | 1 | 2 |

The meaning of a marker depends on the field boundary. For example,
marker 2 starts the stage with zero carry. Between the second and
third fields the same marker represents a total of one. The sum is
the parity of that total, already visible on the fourth marker digit.

Each digit pair selects a raw sequence of these records. Use 0 for A
and 1 for B in the following literal command strings.

| Field | Operand 0 | Operand 1 | Width | Ticks |
| --- | --- | --- | ---: | ---: |
| First | `001001011100000` | `001001011010000` | 240 | 168 |
| Second | `00010110101000000` | `01001010011000000` | 268 | 180 |
| Carry | `0001010000` | `0001010000` | 152 | 96 |

The first two fields advance the marker by the selected bit.
The fixed carry field sends totals 0 and 1 to carry 0, and totals
2 and 3 to carry 1. All eight input combinations take exactly
444 ticks. Eventually periodic streams with common period p yield
a literal western exterior of period 660p. The eastern exterior
is all zeros. In particular finite operands ending in zeros use
one fixed 660-ray western word.

## Lean proof map

All module names have prefix `Rule30.BobbinRelayRailTwentyThreeParallelField`.
Theorems are in `TwentyThree.ArrayBit.Parallel.Field`.

| Module ending | Result |
| --- | --- |
| `Field` | `single` proves local movement for any upstream computation. `Works.follow` composes it. |
| `FieldLinks` | 69 distinct finite certificates check the local movements used in the adder. |
| `FieldWords` | `readFirst`, `readSecond`, `finish` and `advance` give the three-field program. |
| `FieldRead` | `sumAt` and `stage` locate the raw sum and guarantee the outgoing carry marker. |
| `FieldStream` | `stable`, `boot`, `pin` and `period` establish literal stock and launch. |
| `FieldRun` | `leftField`, `rightField` and `pins` locate the independent data. `tick` and `arithmetic` prove the sum and carry on the actual Rule 30 orbit for every prefix length. |
| `FieldPin`, `FieldSwitch` | `contact` and `diagnostic` isolate the generated one-cell transfer. |
