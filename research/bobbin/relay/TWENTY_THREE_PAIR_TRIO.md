# One unsigned bit per three-state command

A Rule 30 program can read an arbitrary sequence of physical bits,
applying a noncommuting sequence of three-state permutations. The
register and one unbounded pulse count travel together. Every
instruction bit has exactly one site in the initial row. The input
spacing and nominal clock are constant within either layout.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio 01011101
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio --counted 0111011011
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_pair_trio*.py'
```

For the counted example the first four commands give register
values 1, 0, 2, 1 and counts 0, 1, 2, 2. The two raw strings `01`
and `10` already distinguish order. In plain mode, from the same
initial state 0, they end at 2 and 0 respectively.

## Commands

| Layout | Bit | Old 0 | Old 1 | Old 2 | Rays | Ticks |
|---|---|---|---|---|---|---|
| Plain | 0 | 2 | 0 | 1 | 212 | 144 |
| Plain | 1 | 1 | 0 | 2 | 212 | 144 |
| Counted | 0 | 1 | 0 | 2 | 260 | 168 |
| Counted | 1 | 2 | 0 | 1 | 260 | 168 |

In plain mode every old count is preserved. In counted mode add
one exactly when the **new** state is 0 or 2. In each layout the two
permutations generate the full group S₃. All six permutations have
representatives of length at most two. The counted pulse update
depends on the path, even for words implementing the same permutation.
For instance, from state 0, the counted words `00` and `111` both
return to 0, adding one or two pulses respectively.

## The row

Ray `n` at time `t` means site `t−n`. The [meter](TWENTY_THREE_PAIR_METER.md)
uses labels O₀, O₁, O₂, O₃. Here 0, 1, 2 correspond to O₂, O₁, O₃
in that order. The pulse count is the number of complete twelve-tick
Q blocks before that marker.

First assemble a raw header `0xf47f` of width 16 and a sequence
of slots. Concatenate these tiles in increasing ray order, low bit
first within each hexadecimal word.

| Tile | Width | Raw word |
|---|---|---|
| A | 14 | 0x3e28 |
| B | 20 | 0xf8ba8 |
| C | 34 | 0x3e2f18ba8 |

The slot begins with C for bit 0 and BA for bit 1. Append
`BABCB` and five A tiles in plain mode. For counted mode append
`BABCBAAB` and five A tiles. The two options transmit the same
twelve-tick carrier through the unread tape. At the active marker,
the slot emits twelve or fourteen full pulses to pay for the clock,
plus the count update indicated above.

The actual initial row uses this stock advanced by eight ray-frame
ticks. Those steps reduce the whole difference between C and BA
to **one** cell. Instruction `j` is its uncomplemented bit at
site `−33−width × j` starting at index 0. All other sites are
unchanged by that choice. This works for every bit sequence. The
replay uses the chosen finite commands and an infinite zero stream
afterwards, giving a fixed periodic western exterior and a blank
eastern exterior. No bit is edited during ordinary execution.

## What can be seen directly

For the boundary before instruction `j`, let `n = 16 + width × j`
and `t = ticks × j`. The single cell at tick `t+4`, site
`t−n` is high exactly when the count is zero. The logical marker
readouts use its actual arrival time. With count `i`, sample ray
`n−1` at ticks `t+12i−6` and `t+12i−2` for `j > 0`. Their sum
is the register label. The initial label is always 0.

The diagnostic decoder reads the zero probe at all candidate delays
`12r` from 0 up to `12j` and uses the first high. Each earlier
sample tests a strictly positive number of remaining pulses. This is
a growing external readout for the **whole integer**. The single
zero cell is present without that decoding. It moves and is clocked.
It is not a stationary alarm, and the ordinary input commands come
from the initial program. An unbounded autonomous machine still
needs live control of subsequent operations.

The [five-label construction](TWENTY_THREE_PAIR_FIVE.md) supports
the larger S₅ group for formula compilation. Its known layouts
for independent input sites cost much more space.

## Proof map

The prefix is `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrio`.

* The base module, `Edges` and `Path` check each local transfer and
  compose both 34-ray settings with the fixed continuation.
* `Run` proves the full transition for arbitrary counts and the
  six permutations. `Sense` proves the direct zero and label reads.
* `Pin` uses a finite light cone to remove the precondition on the
  earlier history of a single pin.
* `Stream` proves continued use of the unaltered stock for any
  command stream. `Physical` gives the single-position initial
  change, the raw zero cell and the marker readout on an ordinary
  Rule 30 orbit.
