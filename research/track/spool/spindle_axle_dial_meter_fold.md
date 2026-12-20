# A timing-only handoff with a live continuation

Two facts can survive the same physical transfer, a signed count and
a Boolean result. The outgoing packet is always the same q2 word.
Only its arrival time carries the pair. A 120-ray receiver separates
the two and sends a complete q0/q1 controller into a second command
tape, retaining the first count as a high digit in the elapsed time.

The distinction from [serial zero tests](spindle_axle_dial_meter_cycle.md)
is what the next computation receives. A zero-test block passes a
Boolean answer about the count. Here the actual nonnegative count
continues to determine the date of each downstream instruction.

## Timing

A fixed ray i is the ordinary Rule 30 site i+t at tick t. Hexadecimal
words have the westernmost ray in their least significant bit.
All counts below start from zero. A Boolean record with truth table
f, operand d and sign s replaces the controller b and adds a charge.

```
b = (f >> (2*b + d)) & 1
count += s*b
```

Here s is −1, 0 or 1. The first tape must have nonnegative final count
for the input in use. Intermediate sums can be negative. The fixed-source
specialization assumes the first tape is safe for both incoming bits.

Let c be the first tape's final count, b its final bit and M a fixed
positive integer determined by the downstream apparatus. A record has
one actual operand and 8M fixed timing pairs. For n records, the nominal
time and westward displacement from the starting register are

```
T = (1752 + 3456*M)*n + 1080
W = (2644 + 5216*M)*n + 1630
```

The final five weighted operations are B, P, B, M, B in execution order,
where the fourth opcode is the trit merge. The resulting q2 arrives at
ray j after T + 96Mc + 12b ticks. Both values of b produce precisely
the same incoming 16 cells. The proof needs only this word and the
ordinary 24-cell seam at 12-tick boundaries through that arrival.

## From time back to control

At age T the 120 cells immediately west of the seam hold
`0xfc43f1c43f10fc434f43263c41002`. They repeat every 96 ticks while
the pulse is pending. Write D = Mc. At each scheduled poll
`T + 96k + 102` the western 16 cells starting at j−144 give

| Condition | Word | Pin j−129 | Control j−136 |
|---|---|---|---|
| k < D | 0x5210 | 0 | 0 |
| k = D, b = 0 | q1 = 0x8710 | 1 | 1 |
| k = D, b = 1 | q0 = 0x9210 | 1 | 0 |

The first high of that moving pin marks the count, for either payload.
The second tape is already present on the same orbit. It consumes the
trit automatically. Neither the polling procedure nor a decoder drives
the subsequent computation. There is no claim about the pin after the
terminal poll, or about a fixed-site halt alarm.

One small continuation is a three-ray register immediately to the west.
Two bits display a value mod 4. A direction bit selects +1 or −1 on
each waiting epoch. Seven ticks after normalization, the payload pin
XORs both the direction bit and the low data bit. The high data bit
also toggles exactly when the direction was reverse and the low bit
was high. A one-site intervention on the normalized trit reverses the
two conditional writes.

## Arbitrary finite downstream computation

Before the exact normalized date, the two rays at the receiver's western
edge follow one fixed 96-tick trace for both payloads. Rule 30 in moving
coordinates has the update

```
x[i] = x[i] XOR (x[i+1] OR x[i+2])
```

For one more ray to the west, the XOR contribution repeats when its two
eastern neighbors repeat. After at most two such periods that ray must
return. By induction, N more rays must return after 2^N periods.
The argument uses only the finite trace ending one tick before the
true normalized output. The eastern continuation after contact is free.

With M = 2^N, prepare the desired N cells for the earliest possible
normalized arrival by inverting that one known trace. This exact
continuation also appears at every possible later arrival. In particular,
an arbitrary second signed tape of m records needs N = 3296m + 346
cells. It starts with the physical bit 1−b and runs all of its own
Boolean and signed commands. If its signed result is z, then after
subtracting the shape-dependent nominal time its finishing date has
the exact offset

```
12 * (8*M*c + z)
```

Thus the first sum is retained as a high timing digit. The second
controller responds to the recovered bit. It does not have random
access to c. The exponential sufficient bound makes this general
construction impractical for a large second tape.

## A small runnable alternative

An inverter of width 24, word `0xbdf7dd`, needs only M = 64.
Its complete 64-step waiting cycle is checked in Lean. After the
actual trit arrives, another 15 ticks yield the full opposite trit,
so its output bit is b. Flipping bit 8 of the normalized trit
changes the displayed output bit on that run. The altered 16-cell
word need not be a valid controller.

Build `orbit_fast` at the repository root and run

```sh
python -m research.track.spool.spindle_axle_dial_meter_fold 00100 1 c0+
python -m research.track.spool.spindle_axle_dial_meter_fold 00100 1 c0+ --flip
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_fold
```

The sample has one record. It produces count 1 and bit 1. The common
q2 arrives at tick 236592, normalization gives q0 at 236682, and
the inverter gives q1 at 236697. The replay reads the first marker
at a fixed pitch of 6144 ticks per possible unit, bounded above by
the number of records. It does not compute the program's answer
to position any part of the board.

## Lean map and limits

The prefix of each module is
`Rule30.TrackSpoolSpindleAxleDialMeterFold`.

* `Run`, `Gate`, `Scale`, `Board` prove the normalized bit and the directed
  two-bit register controlled by it.
* `Drive`, `Period`, `Restore`, `Command` prove common western motion,
  period doubling through the true date and actual execution of the
  restored tape. See `Drive.At.drive`, `Drive.At.block` and
  `Drive.Loaded.prefix`.
* `Stretch`, `Pipeline` construct the sparse encoder and prove
  `Drive.both`, the joint time equation and final trit.
* `Wheel`, `WheelRun`, `WheelCause`, `WheelPins` verify the concrete
  short return, first marker and single-site sensitivity.
* `Program` and `Fixed` prove `Fold.Fixed.signed` and
  `Fold.Fixed.wheel` from an actual next-letter indicator of the
  concrete eight-phase source, with a period-two western tail and
  a blank east.

The layout still allocates a finite tape per subsequent computation.
The general pitch depends on the size of the downstream tape. The
source projection covers one complete eight-phase command. Reusing
the high digit as an operand of an unbounded succession of commands,
generating further storage and a stationary all-time halt equivalence
remain open.
