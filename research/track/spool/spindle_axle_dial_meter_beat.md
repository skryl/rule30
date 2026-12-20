# A counter that rewrites and rereads both bits on every beat

A signed tape supplies a nonnegative integer c and final bit b. A
separate two-bit register starts at any value from 0 to 3. There are c
ordinary iterations, followed by a terminal operation chosen by b.
The number of iterations comes from the generated pulse delay. Both
register bits live on the same two rays throughout.

| Condition | Register operation, modulo 4 | Marker |
|---|---|---|
| Pulse pending | Decrement | 1 |
| Pulse arrives, b = 1 | Decrement | 1 |
| Pulse arrives, b = 0 | Negate | 0 |

A closing 00. instruction sets b = 0 without altering c. With this
option, the marker drops on exactly the last scheduled visit.

## Run it

```sh
python -m research.track.spool.spindle_axle_dial_meter_beat 00100 1 c0+ c0+ --register 1 --close
python -m research.track.spool.spindle_axle_dial_meter_beat 00100 1 c0+ c0+ --register 1 --close --flip low
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_beat
```

The first example starts with the selected source bit 1. The two c0+
instructions keep that value and add one apiece to the count. For the
unedited run the AVX512 replay reports

| Visit | Tick | Register in | Packet | Marker | Release | Register out |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 676410 | 1 | 8710 | 1 | 0 | 0 |
| 1 | 682554 | 0 | 9210 | 1 | 0 | 3 |
| 2 | 688698 | 3 | 4710 | 0 | 1 | 1 |

Setting `--flip low` changes only the low cell immediately after its
initial sample. The next two register reads are 3 and 2. The normalized
controller, schedule, and pulse arrival are unchanged. This intervention
deliberately breaks agreement with the phase used to emit the trit.
The low input and the later high carries still follow the independently
writable counter.

## Registers in space and time

The [signed tape and timing normalizer](spindle_axle_dial_meter_fold.md)
use scale M = 64. If T is the nominal time from tape length, the actual
q2 arrives at T + 6144c + 12b. Number the visits starting at zero and
write R = T + 6144k + 102. A ray i means physical site i+t at tick t.
Rays below are relative to the western edge of the 52-bit receiver.
The Python replay chooses that edge as ray zero.

| Tick | Ray | Physical value |
|---:|---:|---|
| R | 0, 1 | High h and low p |
| R | 52–67 | Normalized controller, 5210 while pending |
| R+35 | 1–16 | 9210 for even or 8710 for odd, with top two bits reversed on release |
| R+35 | 16 | Moving marker |
| R+41 | 1 | The same input low bit p |
| R+42 | 3 | Release g = (k = c and b = 0) |
| R+44 | 1 | New low p XOR NOT g |
| R+45 | 0 | New high h XOR (p if g else NOT p) |

Each pending visit writes h XOR NOT p and NOT p. Exactly these two
values are present at R + 6144 on the same pair of rays. On a release
the writes are h XOR p and p. The initial register and time T determine
the receiver preparation. The observer samples through a bound from
tape length and finds contact in the normalized words.

## Lean results

Module names start with `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeat`.
The 50 eastern receiver rays alternate phase after each 64-epoch wait.
Two more rays hold the data. Each epoch takes 96 ticks. The proof checks
the 256-epoch cycles for both possible relationships between trit phase
and low bit. It then iterates the same 6144-tick transition through any
number of pending visits.

- `Run` proves the physical transition even with an independently
  edited low bit. `Pins` proves both natural writes become both next
  reads, plus the recurring complete trits.
- `Cause` proves that a single edit to the generated release cell
  reverses the low write. A single edit to the low **input** changes
  every subsequent low read and every odd-distance high read through
  contact. All other cells at the edit time stay untouched.
- `End` and `Board` prove the exact output and marker schedule, including
  forced terminal negation. `Program` and `Fixed` connect the signed
  tape to an actual next-letter signal from the eight-phase construction.
- `Port` and `Arrival` cut the first visit at the release pin. They
  provide an alternative receiver with a single physical zero-test bit
  beside an arbitrary independently prepared western continuation.

The marker is valid on one moving ray at the specified visits through
contact. There is no claim about its later values or the intervening
ticks. Timing carries an arbitrarily large count, but the register stores
two bits. Recycling an unbounded result into a fresh command tape and
proving a faithful universal simulation remain open.
