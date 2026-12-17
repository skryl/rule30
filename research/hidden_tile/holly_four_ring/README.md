# A four-slot queue with a head-controlled write

The [four-bit moving packet](../holly_four/README.md) supports a
second queue encoding. This one lets the bit being read at the head
decide what gets appended to the tail. It uses a different codebook
from the [four-command FIFO](../holly_four_fifo/README.md).

Write the queue as a b c d, oldest first. Every operation removes a,
moves b c d forward and writes a new bit. The instruction chooses
which head test to use. Both instructions are verified on all sixteen
states.

| Waiting bits b c d | Instruction N | Instruction C |
| --- | --- | --- |
| 100 | Append ¬a | Append a |
| Any other triple | Append the majority of b, c, d | Same majority |

N takes 1,404 ticks and moves the packet 648 sites west. C takes 1,300
ticks and moves 600 sites west. C and N share the same final 83
elementary commands. The western program specifies the instruction
before the run. The packet supplies all four live arguments.

## A circulating write

Under repeated N, the input 0100 circulates indefinitely.

```text
0100 → 1001 → 0010 → 0100
```

The head test writes a one on the first turn. That same one later
occupies the oldest position. On the same western program, changing
the logical input to 1100 gives 1100 → 1000 → 0000. The all-zero
state remains all zero. A different ordinary program can select C
at a return to 0100 and end the cycle in the same way.

The two logical inputs are whole packets. A separate intervention
establishes the role of **one physical cell**. Whenever the cycle
returns to 0100, flip only the cell 21 sites east of the packet origin.
The next state becomes 1000, then 0000 forever. The other fifteen
starting states recover their ordinary next states after that same
flip. All three waiting entries survive the flip in every case.

## Read it directly

From the origin X at the start of a turn, the readings are

| Slot | Site | Tick offset | Read |
| --- | ---: | ---: | --- |
| a | X + 10 | 31 | Cell |
| b | X − 3 | 37 | Complement |
| c | X + 6 | 11 | Cell |
| d | X + 16 | 0 | Complement |

In the sensitive context 100, site X + 21 at the initial tick also
equals a. Under repeated N, the bit written at the first return is
read at the head three more turns later, on every turn of the orbit.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_four_ring 0100 NNNNNNNN
python -m research hidden_tile_holly_four_ring 0100 NNNNNNNN --flip 3
python -m research hidden_tile_holly_four_ring 0100 NNNCNNNN
python -m unittest discover -s tests -p test_hidden_tile_holly_four_ring.py
```

The first and third examples use ordinary Rule 30 only. The middle
example flips one cell at tick 4,212 and site −1,923. All three
examples still have a four-slot bound. The packet moves. Observing
0000 at its moving address is an external reading and by itself does
not certify a fixed halt alarm.

## Proofs

- [Core](../../../Rule30/HiddenTileHollyFourRingCore.lean) verifies the shared
  command sequence against arbitrary eastern continuations.
- [Turn](../../../Rule30/HiddenTileHollyFourRingTurn.lean) proves both write
  functions, the shifted waiting bits and the single-site intervention.
- [Pins](../../../Rule30/HiddenTileHollyFourRingPins.lean) gives the raw sites
  for each slot and the causal effect on the next youngest bit.
- [Loop](../../../Rule30/HiddenTileHollyFourRingLoop.lean) proves the infinite
  N orbit, periodic western exterior, reread and interruption at any
  cycle return.
