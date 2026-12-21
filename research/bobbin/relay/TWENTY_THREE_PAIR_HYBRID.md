# Two live bits and a signed pulse count

One 87,726-cell block performs **any of 20,736 joint operations**. It reads
the old two-bit register, changes the count by −1, 0, or +1, and sets the two
new bits. Each of the four possible old states has an independent choice of
both outputs. The counter is encoded by an arrival time on the same Rule 30
orbit. The control part is still a four-state machine. No control transfer
from the count back into this instruction has been demonstrated.

## Try it

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_hybrid
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_twenty_three_pair_hybrid.py
```

The replay uses `orbit_fast` when available. Its default program is
`2002/3230 1110/0213 2201/0100`. Each half of a command lists the four old
states in order 00, 01, 10, 11. Before the slash, 0 decrements, 1 holds and
2 increments. After the slash, the numeral is the new bit pair in base four.

| Completed commands | Control | Balance | Raw zero strobe |
| ---: | :---: | ---: | :---: |
| 0 | 00 | 0 | 1 |
| 1 | 11 | 1 | 0 |
| 2 | 11 | 0 | 1 |
| 3 | 00 | 0 | 1 |

Changing the launch bits with `--state 10` keeps every command cell
identical. To test a negative intermediate value, try `0000/1111 2222/2301`.
The Python installer fills independent blocks without computing the register
trajectory. The decoder receives only the initial row and the number of
stages. It reads cells from unedited Rule 30 evolution.

## How the instruction works

At time `t`, ray `n` is site `t−n`. At a cut we use a time sequence of
trits. Each trit is the smaller of 2 and twice the bit on ray `n−1` plus
the bit on `n−2`. The data at a cut are repetitions of the 12-trit pulse
`200212201220` followed by a marker. A passive tile passes a whole pulse
unchanged and restores the tile. This permits an arbitrary pulse count
before the marker.

| Control | Marker | Required chronological prefix |
| :---: | :---: | --- |
| 00 | O₂ | 20020201222 |
| 01 | O₁ | 200212200020 |
| 10 | O₃ | 202121212 |
| 11 | O₀ | 12202122 |

1. An existing [Meter](TWENTY_THREE_PAIR_METER.md) block performs the
   requested arithmetic and rotates the register one quarter turn.
2. A table gives the desired state transition after compensating for that
   rotation. The compiler uses exactly eight elementary gates, each 10,734
   rays wide. The four available elementary gates have tables `0123`,
   `1302`, `2013` and `1323`. The last can merge states, so the compiler
   reaches all 256 maps.
3. Inside each gate another Meter corrects small differences in delay. The
   tile string `0001222112` takes the rotated marker to one of five
   [Prime](../logic_return/bobbin_logic_return_tail_prime.py) labels. Eight
   Prime permutations act on the live label. The string `211000000` takes
   the five labels back to O₀, O₀, O₂, O₁, O₃. Across all four possible
   inputs the combined gain is exactly 626 pulses for each elementary gate.

The net gain of a block is 5,109 plus the signed update. One stage takes
61,308 ticks when measured against a baseline of 5,109 pulses. The pair
launcher occupies 108 rays and the only varying operand cells are at rays
9 and 18. Its output is ready after 62 ticks. The initial block starting at
ray `108+87726*j` depends only on command `j`. An eventually periodic
program gives an eventually periodic western exterior, with zero exterior
to the east.

## Physical readout and its limits

For stage `j`, let `k` be the total pulse count. The signed balance is
`k−5109*j`. Sample trial values of `k` in increasing order using
`t=77+12*k` and `x=−41+12*k−87726*j`. At site `x` and time `t`, all
samples before the actual count are low and the actual count is high. On
this first high, the new register is the bit at `(t,x−1)` and the complement
of the bit at `(t−2,x−2)`. This search is an external readout.

For a nonnegative balance there is a simpler physical observation. At
`(77+61308*j,−41−26418*j)` a single raw bit is high exactly when the balance
is zero. This is a moving, scheduled test. The current command does not use
this bit to decide its result, and no permanent stationary halt alarm is
claimed here.

## Lean checkpoints

All files have the prefix `Rule30/BobbinRelayRailTwentyThreeParallelFieldPairHybrid`.
The namespace ends in `Field.Pair.Hybrid`.

| Suffix | Result |
| --- | --- |
| (none), Gate | Marker conversions and four equal-gain, equal-width generators |
| Table | `run` executes an arbitrary control update with count and suffix preserved |
| Op | `Op.raw` adds pulses directly, `Op.step` accounts for a baseline debit |
| Stream | Independent infinite stock and restoration under a pulse |
| Orbit | `change`, `first` and `tick` give the signed recurrence and raw cell laws |
| Layout | `window` and `periodic` prove the initial block and exterior layout |
| Read | `decode` recovers both control bits from raw cells at first arrival |
