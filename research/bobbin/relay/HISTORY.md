# Earlier writes fire local gates again

Start with two live bits. Each frame supplies two binary operands x,y
and an opcode b. It updates the two running parities, deposits the
new pair and b in **three adjacent raw cells**, and keeps the pair
for the next frame. After L frames, each of those L records reappears
in reverse order, every 42 ticks. Each reappearance fires its OR or NOR
one tick later. The row runs untouched.

The physical history can grow without a preset bound on the number of
frames. The readouts use moving locations at scheduled dates. Adjacent
readouts occur roughly 504 rays apart. Each is a local computation.
They do not form a chain where one popped result drives the next pop.
A program-controlled read/write stack and a stationary alarm remain open.

## Replay five frames

```sh
lake build Rule30.BobbinRelayRailCapacity
python -m research.bobbin.relay.bobbin_relay_rail_stack
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_stack.py
```

The script uses equivalent scans up to the common return and then
runs ordinary forward ticks. Start from 00. Use the frames 101, 110,
011, 111 and 100 in that order.

| Ticks after return | Frame index | Deposited bits | Output one tick later |
| --- | --- | --- | --- |
| 24 | 4 | 010 | 0 OR 1 = 1 |
| 66 | 3 | 111 | 1 NOR 1 = 0 |
| 108 | 2 | 001 | 0 NOR 0 = 1 |
| 150 | 1 | 010 | 0 OR 1 = 1 |
| 192 | 0 | 101 | 1 NOR 0 = 0 |

In a separate copy, invert only the first operand at frame 0's
**original write**. At the last reading the triple becomes 001 and the
next output becomes 1. The theorem applies to either operand of any
frame and to every later return, however many frames have passed.
The other operand and the opcode at that reading stay the same.
Other intervening computations may change.

## Encoding and dates

Use the [five-state register](RAIL.md), coding pairs 00, 01, 10, 11
by states 1, 3, 4, 2. The control sequence for one frame is

```text
0 x 1 1 y b 0 0 0 0 0 b 1 1
```

Each operand occurs once in this instruction stream and the opcode
occurs twice. Packing these instructions for the initial row can
spread one changed bit over several sites.

Frame j writes at instruction m = 14j+6. At tick
2^(36m+72)−3m, rays r through r+2 hold the two new operands followed
by b, where r = 36m+3+2b. Ray r is site t−r at tick t.
Rule 30 at the middle physical site one tick later computes
`b XOR (first OR second)`.

Take the common return T = 2^(504L+72)−42L. At
T+24+42(L−1−j) the same three rays hold the deposited values again.
This date differs from the original write by a multiple of a whole
period of the prefix containing the three rays. The period applies to
any edited prefix as well. That is why the single diagnostic change
survives through every later replay.

* [Stack](../../../Rule30/BobbinRelayRailStack.lean) proves the
  accumulation, deposition and fixed periodic exteriors.
* [Replay](../../../Rule30/BobbinRelayRailReplay.lean) gives exact
  dates on one orbit and the gate at each reading.
* [History](../../../Rule30/BobbinRelayRailHistory.lean) proves that
  changing one stored operand once changes every later replay of that
  operand. The gate output changes exactly when the other operand is low.
* [Capacity](../../../Rule30/BobbinRelayRailCapacity.lean) shows that
  all 4^L payload histories are possible. This capacity test supplies
  the successive XOR differences of a chosen history as input.
  The initial register is independent, and the periodic exterior is
  shared across lengths and payloads for a fixed opcode.

A [later replay](REENTER.md) can redirect both operands of a fresh write.
