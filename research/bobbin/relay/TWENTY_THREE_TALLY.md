# One raw operand per signed update

A single Rule 30 orbit sums signed unit changes. With a fixed alternating
sign program, a pair of physical operand bits can add one, subtract one
or hold. At tick eight every operand occupies exactly one site. The
computed integer may cross zero in both directions. A separate moving
one-cell sample per instruction detects the first negative value.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_tally 101001010101101010 --flip 4
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_tally.py'
```

The example uses the alternating sign program. Slot indices start at
zero. The ordinary run reaches −1 after slot 9, reaches −2 after slot 11
and recovers to +1 after slot 16. A separate diagnostic changes just one
cell at tick 8 in slot 4. The first negative result then occurs after
slot 11, and the final result is +2. The ordinary run has no edits.

## One clock for both signs

As in [the live contact construction](TWENTY_THREE_WRITE.md), ray
`n` means site `t−n` at tick `t`. Use its same 16-bit header and blank
east. The initial value is zero or one, set by the header bit at site −9.

Slot `j` starts at ray `n = 16 + 336j`. Store each hexadecimal word
low bit first in increasing ray order. Start each slot with one
`A = 3e28` (14 bits), then a 34-bit operand, then an 18-symbol sign
field. The sign symbols 0 and 1 stand for A and `B = f8ba8` (20 bits).

| Field | Choice | Word or symbol sequence |
|---|---|---|
| Operand | 0 | `3e28f8ba8` |
| Operand | 1 | `3e2f18ba8` |
| Sign | Plus | `100010010101010000` |
| Sign | Minus | `010000001011100010` |

The same 336-ray stride and 228-tick clock work for both signs and
both operands. All slots are installed at initialization. An eventually
periodic pair of sign and operand streams has an eventually periodic
western exterior. The alternating example uses the same two-slot period
for every operand string, continuing with zeros after the string ends.

## Registers on an unedited orbit

Let `i` be the **absolute** number of complete twelve-tick pulses on
the slot boundary before its marker. Let `c` be the one-bit carry on
that marker. Each operation computes `c' = c XOR d` from the incoming
carry and operand `d`. The number of additional pulses is as follows.

| Sign | Operand | Carry 0 | Carry 1 |
|---|---:|---:|---:|
| Either | 0 | 19 | 19 |
| Plus | 1 | 19 | 20 |
| Minus | 1 | 18 | 19 |

The integer at slot `j` is `2i + c − 38j`. The table adds or subtracts
exactly one when enabled. For example, a high carry and an enabled
plus instruction generate one additional pulse above the usual 19 and
clear the carry. That is the ordinary binary carry into the higher part
of the count. The sign field for the same raw operand can instead borrow
a pulse on an enabled minus with low carry. A negative integer means
the marker leads the reference schedule. The absolute pulse train
continues uninterrupted.

The diagnostic replay recovers `i` by sampling ray `n` at tick
`12r + 9` for each candidate `r` from `floor(37j/2)` to
`floor((39j+1)/2)`. The first high gives `i`. Ray `n−1` at
`12i + 6` gives `c`. This explanatory readout scans a growing window.

For the first negative result alone, sample the single physical site
`−127 − 108j` at tick `225 + 228j`. As long as the integer entering
slot `j` is nonnegative, this cell is high precisely when the next value
is negative. Over an unbounded run a high occurs if and only if a signed
prefix is negative. This is a moving, clocked detector. The theorem makes
no guarantee about its individual readings after the first negative
result, or about a fixed site at arbitrary times.

## What is writable?

At any pending visit `0 ≤ r ≤ i`, the operand appears complemented on
ray `n + 31` at tick `12r + 8`. Two ordinary orbits with only that
operand changed at initialization differ at **just this one raw cell**
on each of those rows. The experiment flipping that cell therefore
matches the entire future of the alternative setup. At tick eight the
same statement holds simultaneously for any set of changed operands,
even infinitely many. Holding the signs fixed and setting pairs of slots
to `10`, `01`, `00` or `11` performs +1, −1, hold or add then subtract.
For `11` the intermediate state is visible.

This is a conditional arithmetic update on an unbounded signed register.
The operands in the ordinary stream are fixed at initialization.
The diagnostic writes test causality. An autonomous computation that
generates future operands and can repeatedly branch on the result still
requires a further construction.

## Proof map

The Lean modules have prefix
`Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTally`.

| Suffix | Main results |
|---|---|
| Base, `Head`, `Paths`, `Run` | Certified finite transitions, arbitrary incoming duration, arbitrary western continuation. |
| `Signed` | Matched 228-tick addition and subtraction on nonnegative inputs, including a raw underflow test. |
| `Pin`, `Array` | Full-site equality after a pending operand change and arbitrary simultaneous changes at tick eight. |
| `Stock`, `Flow` | Literal periodic layout, exact signed value and recovery of arbitrary negative or positive values. |
| `Alarm` | The moving raw alarm occurs iff some prefix is negative, by induction through the first crossing. |
