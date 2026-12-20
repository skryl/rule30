# An unbounded counter driven by the full adder

The [literal two-stream adder](TWENTY_THREE_FIELD.md) can accumulate
its own calculated sum bits. A late field selects add, subtract or
hold for an unbounded pulse counter. The input row contains the three
independently chosen fields per digit and one carry bit. All counter
updates occur on the same untouched Rule 30 orbit.

The first illegal subtraction is visible at one raw cell on a fixed
schedule, with no need to compute the current count, carry or sum.
At instruction j inspect site −279 − 260j at tick 537 + 540j.
A first high is equivalent to an attempt to subtract one from zero.
All scheduled samples stay low for every execution with legal debits.

The alarm moves and is sampled once per instruction. The construction
does not prove silence between samples at a stationary detector.
A [continuous moving detector](TWENTY_THREE_FENCE.md) now checks every
tick and signals the same underflow with a fixed 13-cell word.
A [mixed program](TWENTY_THREE_PROGRAM.md) now feeds zero or
positive decisions back into later arithmetic. Those comparisons
clear the count. Preserving unbounded memory across the decisions
remains open.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_meter
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_meter --a 10100101 --b 00000000 --ops '+-+-+-+-'
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_meter.py'
```

Operands here are written in execution order, low bit first. Each
program character pairs with the operand bits in the same position.
The default demonstration emits sum bits `1100101100`, updating the
register from 0 through 1, 2, 2, 2, 3, 3, 2, 1, 1 and 1.

For a paired experiment with just one changed bit, run

```python
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import first, switch

for c in (0, 1):
    print(first(switch(15, c), 100))
```

Carry zero produces a first hit at instruction 63. Carry one gives
no hit in that finite replay. The theorem `Pair.quiet` extends silence
on the schedule to every future instruction for carry one.

## How a sum drives the counter

The time-zero operands use the same first two fields as the literal
adder. The former carry field is replaced by one of three 292-ray
words. In this table 0 denotes the 14-ray word `0x3e28` and 1 denotes
the 20-ray word `0xf8ba8`. Both are read low bit first.

| Operation | Raw field selector | Elapsed pulses on sum zero | On sum one |
| --- | --- | ---: | ---: |
| Hold `.` | `10101011101000110` | 16 | 16 |
| Subtract `-` | `00011101110001110` | 16 | 15 |
| Add `+` | `10101110111010000` | 16 | 17 |

At a boundary the chronological pulse is the trit word
`200212201220`. A value i consists of i copies of that word before
the physical carry marker. The carry markers begin
`20020201222` for zero and `200212200020` for one. Both disagree
with an uninterrupted pulse before it completes. Every additional
pulse advances the orbit twelve ticks while leaving the entire
unprocessed operand and instruction suffix unchanged at the end
of those ticks.

For the digit pair a, b with incoming carry c, the full adder
forms the four-valued total a + b + c and its low bit z. The first
two fields take 29 pulses. Each of the three possible last fields
restores the correct binary carry for that total. Its pulse cost
depends on z as in the table. Relative to a reference clock of
45 pulses, the marker therefore arrives at the next boundary with
i + z, i − z or i leading pulses. The output preserves every later
field. An illegal subtraction is the unique case where the marker
arrives one pulse before that reference clock.

## Raw positions

At instruction j the reference tick is t = 540j, and the boundary
ray is n = 16 + 800j. Ray r at tick T occupies ordinary site T − r.
The following results hold up to and including the first illegal
instruction. Write i for the incoming counter value.

| Event | Tick | Ray |
| --- | ---: | ---: |
| Operand a | 0 | n + 160 |
| Operand b | 0 | n + 261 |
| Zero bit | t + 9 | n |
| First pulse scan high | t + 12i + 9 | n |
| Carry c | t + 12i + 6 | n − 1 |
| Sum z | t + 12i + 351 | n + 507 |
| Underflow | t + 537 | n + 800 |

For a full trace the replay finds the first high at ticks
t + 9, t + 21, t + 33 and so on. The index of this first high
is exactly i. This is an external decoding operation used to
locate the arithmetic bits. The alarm-only replay `first` ignores
that scan and checks just one raw cell per instruction.

## Fixed periodic controller

Keep operation pairs `+-` forever and the right operand zero.
With initial carry zero, each left pair `10` increments the register,
`01` attempts to decrement it and `00` leaves it unchanged.
The exterior consists of a fixed 1600-ray western word and zeros
in the east.

After m increment pairs and n decrement pairs with n ≤ m, the raw
zero pin is high exactly for m = n. No finite summary of the first
m pairs can suffice for all common continuations. If two lengths
m < k shared a summary, m decrement pairs would force different
answers on the same continuation. The Lean proof also checks
that the literal suffixes agree at the two prefix boundaries.

The single-bit experiment uses the same controller and a left
sequence of one `00`, m copies of `10`, m + 1 copies of `01`, then
`00` forever. The only varying initial cell is site −9. If high,
the first addition deposits one pulse. Both runs have carry zero
after the first digit, but the deposit buys one extra legal debit.
If low, the first underflow occurs at instruction 4m + 3. This works
for arbitrary m.

## Lean proof map

All modules have prefix `Rule30.BobbinRelayRailTwentyThreeParallelField`.
The main namespace is `TwentyThree.ArrayBit.Parallel.Field`.

| Ending | Main results |
| --- | --- |
| `Debit` | `adjust`, `execute` certify the three alternative late fields. |
| `Register`, `Zero` | `next`, `result`, `zeroAt` give a complete instruction with arbitrary input count. |
| `Meter` | `launch`, `left`, `right`, `control`, `period` establish the literal initial row. |
| `MeterRun` | `Meter.position`, `test`, `read` lift every legal prefix to actual Rule 30 samples. |
| `MeterScan` | `Meter.decoded` proves recovery of the count and arithmetic from physical samples. |
| `MeterAlarm` | `Meter.first`, `infinite` prove the exact moving alarm schedule. |
| `MeterPair` | `Meter.Pair.same`, `equals`, `unbounded` give the fixed-controller separation. |
| `MeterSwitch` | `Meter.Pair.cell`, `exterior`, `spent`, `quiet`, `fire` prove the one-bit experiment. |
