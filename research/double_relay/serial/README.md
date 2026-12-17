# One measurement per tick for the moving two-counter reader

The [four-site event clock](../pulse/README.md) can be replaced
by a single probe. Begin one cell west of the rightmost one in a
signed installation. At an opening at C, take the following steps.

1. Read the current gate at C.
2. On the next tick, move to C − 11. A high means the previous gate
   was the final result. Stop. On a low, stay at this same site.
3. Keep the last six readings there, oldest first. As soon as they
   have the form **a 1 b 0 0 1**, report the signed digit with high
   bit **a XOR b** and low bit **1 − b**.
4. On the very next tick start again from step 1 at C − 9.

There is no supplied period, tape length, sign or arrival date.
Successive probes jump eleven sites west and then two east. This
is an external observer with a moving position and finite control.
The evolution itself uses only Rule 30.

## What the probe hears

| Digit | First twelve samples at C − 11 | First matching window |
|---|---|---|
| 0 | 011101111001 | 111001 |
| 1 | 001010010001 | 010001 |
| 2 | 011101011001 | 011001 |
| 3 | 001010110001 | 110001 |

[Serial.signal and truth](../../../Rule30/DoubleRelayPulseSerial.lean) certify
these traces and the first match. [Serial.first](../../../Rule30/DoubleRelayPulseSerialTap.lean)
proves the terminal test. [Serial.read and Read.unique](../../../Rule30/DoubleRelayPulseSerialRead.lean)
give the entire measured transcript for every legal signed tape.
Each next gate is read exactly thirteen ticks later. The final
gate arrives at tick 13n on an n-digit tape, with confirmation
one tick later, including n = 0.

If one keeps the probe on C − 11 for an extra tick, the result
also distinguishes the key. Moving back to the gate instead gives
a measurement of the value actually written. [Serial.edited](../../../Rule30/DoubleRelayPulseSerialEdit.lean)
proves that flipping the sign at C − 7 after eleven ticks changes
that measurement and preserves the digit samples, followed by a
valid reading of the entire remaining tape.

## Instruction recovery

[Serial.binary](../../../Rule30/DoubleRelayPulseSerialFrame.lean) proves that
for every binary Y the measured sequence on the [Fold frame](../frame/README.md)
installation decodes the full two-counter computation from (0,Y).
Read the first gate and three digits of each group of eleven, remove
the three fixed header masks and emit its ordinary source labels
and branch decisions. The final gate is the binary digit parity of Y.
This uses the current prepared sequence of frames. It leaves open
the construction of a general two-counter interpreter.

[Serial.both](../../../Rule30/DoubleRelayPulseSerialPair.lean) covers independent
binary X and Y on the [paired installation](../frame_pair/README.md).
Each group of eleven digits takes 143 ticks. Comparing the third and
fourth digits supplies a fourth command bit. The same single-cell log
then decodes the complete 32-label execution and, under the
[second interpretation](../slope/README.md), the complete 40-label
execution with two transfer rates. This extra bit costs no extra sample.
The two tables have the same final answer, and their intermediate
register values can differ.

The [Mixer column](../../quick/mixer_beat/README.md) suggested searching temporal
windows. Its stationary detector and this moving digit reader use
different Rule 30 trajectories. The Python checks also replay actual
edits and check all 48 local cones and every requested coordinate.

```sh
lake build Rule30.DoubleRelayPulseSerialFrame Rule30.DoubleRelayPulseSerialPair
python3 -m research double_relay_serial 9
python3 -m research double_relay_serial 9 --digits
python3 -m unittest tests.python.double_relay.test_double_relay_serial
```
