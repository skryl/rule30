# Using a pulse to write a register

The [delay experiment](README.md) stores a number in the arrival time
of a traveling pulse. A waiting cell can turn part of that time into
a physical bit. With several waiting cells, the bit can change a sum,
choose a register update, and drive a further write. All input cells
are set before the first tick.

In these notes ray r means site `t+r` at tick t. The receiver moves
east at one site per tick, even though the pulse travels west through
the rays. T is the time the pulse meets the receiver. Boolean bits
count as 0 or 1 in arithmetic.

## A concrete run

Install writer `1`, query `0`, control word `1`, one extra lap and
bias 1. At tick **193,233** the receiver sees the pulse. One tick
later the three-bit register reads 3. Eight more ticks carry it to 4.
At the following tick the new high bit toggles the next cell. With
writer and query both `1`, empty control word and no extra lap,
contact is at tick **38,269** and the register stays at 1.

From the repository root run

```sh
make orbit_fast
python -m research.general.grid_delay.grid_receiver 1 0 1 --laps 1
python -m research.general.grid_delay.grid_receiver 1 1
GRID_DELAY_LONG=1 python -m unittest discover -s tests/python/general -p 'test_grid_receiver.py' -v
python -m unittest discover -s tests/python/general -p 'test_grid_running.py' -v
```

[grid_receiver.py](grid_receiver.py) builds the literal row and
asks the native simulator for ordinary Rule 30 samples. A separate
short check replaces the long approach by the proved pre-contact
clock and the arriving pulse. The long tests replay all eight
three-bit writers for each of two control settings. The tests in
[test_grid_running.py](../../../tests/python/general/test_grid_running.py)
also scan the raw orbit for the first contact marker.

## Turning time into a bit

The simplest installations put a short receiver just west of the ray
`r = −49,104 × k` reached after k laps of [Order](README.md).
Write P for the number whose bits are the writer's prefix parities,
Q for the query value, and `K = max(1, 2^n−1)` for their common
width n. The two numbers are read least significant bit first.
Before contact the incoming pair repeats every 34 ticks. The receiver
takes 68 ticks to return. At contact, ray `r−4` then contains

```
b = (K + P − Q + k) mod 2.
```

This bit serves as an actual arithmetic operand. The following
receivers are alternative initial rows. In the packed constants,
bit zero denotes the westernmost receiver cell.

| Receiver | Cells immediately west of r | Readout |
| --- | --- | --- |
| [Half adder](../../../Rule30/GridDelayReceiver.lean) | Six cells, packed as 36 or 39 for operand u | At T+7 rays r−6 and r−5 hold the carry and sum of u+b. |
| [Full adder](../../../Rule30/GridDelayFullAdder.lean) | Nine cells, packed as `289 + 2(1−u) + 4v` | At T+10 rays r−9 and r−8 hold the carry and sum of u+v+b. |

Changing either full-adder operand changes just one initial cell.
[Adder.single](../../../Rule30/GridDelayAdder.lean) and
`FullAdder.interventions` also test a copy of the row with one cell
changed at contact. Flipping b always changes the sum. In the full
adder, changing the first cell of the pulse instead changes the carry
when v or b is high and the sum otherwise.

## Writing two bits and testing the new value

For the remaining experiments, put the receiver at ray 0. The finite
[Supply.row](../../../Rule30/GridDelaySupply.lean) has blank tails on
both sides. It contains the receiver, k copies of the lap, a control
word v, the writer and query, and a fixed launcher. The installation
uses the input literals. The derivation of the time and the control
bit s belongs to the verification.

The control bit is the final parity of v. Each 1 in v flips it. The
two additional inputs determine the delay. In terms of the established
[Drift arrival](../../../Rule30/GridDelayDrift.lean), the formula is

```
T = Drift.arrival(v,k) + 37,536 K + 34 (K + P − Q).
```

The five receiver cells on rays −5 through −1 are packed as
`24 + 2(1−a mod 2) + floor(a/2)` for a two-bit bias a. Here the
middle term is twice the complement of the low bit of a. Ray −6
starts high. Everything farther west starts low. The five cells have
a waiting period of 136 ticks. Let h be the unique value from 0 to 3
with `T = 19 + 26s + 34h` modulo 136.

[Supply.write](../../../Rule30/GridDelaySignal.lean) proves the following
operations on one run. Read the pair at −5, −4 with the high digit
first.

| Time | Result |
| --- | --- |
| T+1 | The pair holds `q = (a + h + s) mod 4`. |
| T+2 | Ray −3 holds `NOT s`. |
| T+9 | The same pair holds `q′ = (q + s) mod 4`. |
| T+10 | The bit at −6 toggles exactly when q′ is nonzero. |

[Increment.assign](../../../Rule30/GridDelayIncrement.lean) checks the
two input channels independently. On a diagnostic copy one may
replace the pair at T+1 and the selector at T+2. The requested
hold or increment is then applied to the requested pair.
[Tape.automatic](../../../Rule30/GridDelayTape.lean) proves a more
general version on a Drift installation with arbitrary lower tape.
The two bits d, e immediately west of the pair also change. Their
values at T+9 in terms of the values at T+1 are

| s | d′ | e′ |
| --- | --- | --- |
| 0 | `NOT d` | `e XOR NOT (d XOR [q=3])` |
| 1 | `d XOR [q=0 or q=3]` | `e XOR [q=0]` |

At every tick distinct initial tapes of a fixed width are still
distinguishable on that same interval when the cells to the east
agree. The rightmost differing bit cannot disappear.

## Three bits and two consecutive instructions

Choose bias 1. Write L for `2x(−5) + x(−4)`, where x is the current
row in the moving frame. Before contact the plain binary value
`R = 4x(−7) + L` counts modulo eight. At ticks `11+34m` and
`19+34m` through contact it is `(4+m) mod 8`. The pulse arrives
on one of those readings. At T+1 and T+9 use the same slightly
different readout

```
J = 4x(−7) + ((L+3) mod 4).
```

At T+1 this equals the contact value R if `R mod 4 = 1`, and
`R XOR 4` otherwise. At T+9 it has increased by s modulo eight.
[Running.result](../../../Rule30/GridDelayRunning.lean) proves the
relation between the two readouts. [Octet.carry](../../../Rule30/GridDelayOctet.lean)
proves the carry into the high bit and its direct use one tick
later at −8 when the original low digits of J were 3. The three-bit
claim uses the full arriving pulse. The independent selector
intervention above is proved for the two-bit register.

The intervening operations explain how a newly written value gets
used. The command cell −3 reads `NOT s` at T+2 and s at T+3.

| Command s | Pair L at T+3 | Pair at T+4 |
| --- | --- | --- |
| 0 | `(R+1) mod 4` | `(−L) mod 4` |
| 1 | `3−(R mod 4)` | `3−L` |

At T+3 write B and C for the cells at −7 and −8. Cell −6 now
reports whether L is nonzero. At T+5 cell −8 holds
`C XOR (B AND [L≠0])`. [Instruction.all](../../../Rule30/GridDelayFreedom.lean)
shows that all sixteen choices of L, B and C can occur for either
command. [Instruction.run](../../../Rule30/GridDelayChain.lean)
establishes both operations. Its companion `two_choices` tests
independent settings of the selector in diagnostic copies. The two
commands on the original orbit are linked.

There is an especially simple case when R is 7. L and B are then
both zero at T+3. The second operation writes `3s` at T+4. At T+6
rays −8 and −9 hold `C XOR s` and `C AND s`. Ray −10 has toggled
by `C OR s` and is restored one tick later. See
[Delivery.ordinary](../../../Rule30/GridDelayDelivery.lean).

### Finding the instruction without predicting T

At each tick t look for three samples with values 0, 1, 0 at the
following time and site pairs.

```
(t, t)     (t+2, t+1)     (t+5, t+5)
```

[Marker.detects](../../../Rule30/GridDelayMarker.lean) proves the first
match ends exactly at contact. All three samples also follow from
the twelve sites `t−1` through `t+10` of a single row by five local
steps. This is a moving start test. It does not claim uniqueness of
matches after the operation.

## How much can the row store?

The first three additional storage rays are −7, −8, −10.
[Reservoir.tap](../../../Rule30/GridDelayReservoir.lean) defines the
rest by successive doublings of the waiting period. The addresses
depend on the bias and the index. For a fixed query of length n+2,
fixed control word, lap count and bias, changing only the writer can
produce **every** assignment of the output pair and the first n
storage bits at T+9. The proof is [Supply.complete](../../../Rule30/GridDelayReach.lean).
Different writers can have different contact times.

Now fix one writer. [Return.growing](../../../Rule30/GridDelayGrowing.lean)
gives a common period for returns of that output and any chosen
finite prefix of its storage bits. At those same instants, another
sequence of initially blank rays farther west displays every finite
assignment, over and over. Its first chosen bit immediately drives
the next cell by XOR. The proved period is a large power of two.
It is an existence bound. The numerical tests exercise shorter
examples rather than waiting for these returns.

Two different causal checks help interpret those readings.

* [Ladder.effect and Ladder.reusable](../../../Rule30/GridDelaySection.lean)
  take a complete interval of cells generated at a real phase of the
  run. With that interval above the target, the target receives a
  definite XOR update for either initial target value and every
  lower tape. The interval is restored after a power of two visits.
  A signed AND can be selected by varying two designated bits of the
  generated word. This comparison substitutes the entire intervening
  interval, including gaps between selected rays.
* [Broadcast.many](../../../Rule30/GridDelayBroadcast.lean) instead
  changes just one source cell at a repeated return with a clear
  interval. Every selected lower target changes at the earliest
  possible tick, half the distance rounded up.

The original fixed-site alarm and these receivers concern different
installations. This calculation has a single input pulse. Recurrent
storage is proved, but the lower cells cannot send a branch decision
back east through the moving frame. The smaller [five-cell seed](FIVE.md)
shows repeated use of a generated register without any launcher or
externally scheduled commands.
