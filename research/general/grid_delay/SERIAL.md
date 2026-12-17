# One generated bit, three later writes

Start with the same [five ones](FIVE.md), at sites −1 through 3
on an otherwise blank line. At tick t look at the **23 sites from
t−21 through t+1**. Twenty zeros followed by three ones mark the
start of a four-bit addition. This pattern occurs exactly at ticks
`512m` for nonnegative integers m. Every sample below uses the same
ordinary Rule 30 orbit.

The marker lets a listener begin at any time. The listener moves one
site east per tick. A ray r means the site `t+r` at the time of a
reading. None of the operations require a listener or a change to the
initial conditions.

This same controller also operates on an [arbitrary literal tape](TAPE.md)
beginning at ray −30. Its clock and upper arithmetic are independent
of the tape contents.

## Reading the register

Let T be the tick at a marker. Read d, p and z on rays −22, −23
and −25 at T. They are the first three binary digits of m, least
significant first. The intervening ray −24 holds `q = p AND NOT d`.
The fourth digit B can be read in either of two ways.

* At T+35, ray −29 holds B directly.
* At T, take the bit at −29 and XOR it with p, z and `q AND z`.

[Serial.marker and Serial.read](../../../Rule30/GridDelayFiveSerial.lean)
prove the marker and the readouts. The four register rays are entries
6, 7, 8 and 9 of the same unbounded sequence of [storage taps](FIVE.md).
All sixteen register states occur alongside every finite word on the
next taps. This recurrence is [Serial.all_inputs](../../../Rule30/GridDelayFiveSerialReturn.lean).

## Using a value after it changes

At T+2 the register has written a new value to ray −25. Call it v.

```
v = z XOR (d AND NOT p)
```

This operation is a Toffoli gate with one inverted control. The
controls d and p retain their original values at T+2. Several later
writes use v.

| Time | Ray | Value |
| --- | --- | --- |
| T+3 | −26 | The previous bit at −26 XOR `(v OR q)` |
| T+236 | −29 | `H = B XOR d XOR (d AND p AND v)` |
| T+348 | −29 | `B XOR (d OR NOT p) XOR v` |
| T+512 | −25 | `v XOR d` |
| T+547 | −29 | `H XOR d` |

For example, at tick 512 the four digits d,p,z,B are 1,0,0,0.
The first gate changes z from 0 to 1. This new value toggles the
neighbor at tick 515. At tick 860, ray −29 is 0. Setting only v to
0 on a copy of the tick-514 row would instead produce 1 at tick 860.

The distinction between two of these writes matters. At T+236 the
term involving v is masked unless d and p are both high. At T+348
changing v **always** changes the answer. These are physical claims
about a one-cell change, supported by [Serial.choose](../../../Rule30/GridDelayFiveSerialGate.lean).
That theorem leaves every other bit in the tick-T+2 row alone. The
companion `Serial.serial` gives the values on the unedited run.

At T+512 the four digits have advanced from m to m+1 modulo sixteen.
In particular the third digit is now `z XOR (d AND p)`, and the
fourth is `B XOR (d AND p AND z)`. The fourth digit is observed
directly 35 ticks later. [Serial.reuse](../../../Rule30/GridDelayFiveSerialReturn.lean)
proves that replacing just the earlier H at T+236 with any bit a
forces this direct read to become `a XOR d`. That is a 311-tick
causal link across the intervening write.

## Recognizing each operation from one row

No elapsed-time counter is needed. Read these nine rays in order.

```
2, 0, −1, −3, −4, −12, −13, −16, −20
```

[Clock.same and Clock.snapshot](../../../Rule30/GridDelayFiveClock.lean)
prove that the resulting nine bits distinguish all 512 phases.
In particular, the following patterns identify the indicated reads.

| Time within the cycle | Nine current cells |
| --- | --- |
| 0 | `111000000` |
| 2 | `100010000` |
| 3 | `011100000` |
| 35 | `011101111` |
| 236 | `110101000` |
| 348 | `110111100` |

There are two simpler tests that use highs alone. All seven cells
in a row of this table are high together exactly at its stated phase.
Requiring an eighth high at −29 then detects the corresponding
output when it is one. [Clock.detects](../../../Rule30/GridDelayFiveFlags.lean)
covers every tick, including the intervals between operations.

| Output | Seven required high rays |
| --- | --- |
| B at phase 35 | −20, −18, −16, −15, −14, −12, −1 |
| H at phase 236 | −21, −19, −15, −12, −10, −9, 1 |

## What the proof checks

The first 33 rays from −29 through 3 have only sixteen possible
configurations at the markers. Every site farther east is blank.
Lean checks the complete 512-tick update of those configurations and
the intermediate gate calculations. A separate argument shows why
these checks continue to apply with arbitrary data farther west.
The finite controller cannot read that farther data back to the east
in this frame. The result is a repeated calculation with generated
operands. It has no arbitrary program and no stationary halt alarm.

The [moving address rule](GAPS.md) instead follows operations deep
into the generated cells. It has a different limitation. Its apparent
jumps eventually settle into a simple progression.

## Replay

From the repository root run

```sh
python -m research.general.grid_delay.grid_serial
python -m unittest discover -s tests/python/general -p 'test_grid_serial.py' -v
```

[grid_serial.py](grid_serial.py) scans for the marker on successive
rows. The last six columns show the intermediate v, the direct B,
the two writes at −29, the next z and the next direct B. The
[tests](../../../tests/python/general/test_grid_serial.py) also
check the one-cell changes and every joint assignment of the four
register bits and four further generated taps.
