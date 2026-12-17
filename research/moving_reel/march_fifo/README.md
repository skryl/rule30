# Two pending bits with Boolean feedback

Ordinary Rule 30 now implements a two-place queue. In one round
it presents the two stored bits in order at a moving port, drops
the first and appends the result of any two-input Boolean function.

```text
     first read    second read
         ↓              ↓
        [a]            [b]       →       [b]   [f(a,b)]
```

Both new bits are the physical inputs of the next round. For
example, a single repeating XOR instruction generates

```text
01 → 11 → 10 → 01 → 11 → 10 → …
```

[Fifo.live](../../../Rule30/MovingReelMarchFifoRun.lean) proves the recurrence
for the actual cells on one orbit, for every round and every stream
of gates. The initial row contains the instructions and two input
bits. It does not contain a list of the computed answers.

## Where to read

A pass takes 26 ticks and moves the origin 13 sites west. The input
bits a and b start independently at sites 12 and 11, in the word
`0x94577 + 4096a + 2048b` on cells 0 through 23, low bit first.
Two KEEP passes put them in the stored representation.

| Stored pair | 24-cell stored word | After the first read |
| --- | --- | --- |
| 00 | 4f98f7 | ef2000 |
| 01 | af98f7 | a72000 |
| 10 | f7d8f7 | a0d000 |
| 11 | 1598f7 | 817000 |

The four stored records agree for 14 cells. An extra two KEEP passes
preserve both bits. [The common read](../../../Rule30/MovingReelMarchFifoCode.lean)
returns a at offset 12 with the preceding 12 cells all zero. The
second command presents b at the same offset one pass later. The
choice among [16 commands](../../../Rule30/MovingReelMarchFifoGate.lean) depends
only on the gate. Three KEEP passes restore the stored format, with
b first and the new result second.

For round n starting at zero, the stored word is present at tick
52+130n, starting at site −26−65n. The first read is at tick
78+130n and site −27−65n. The second read is at tick 104+130n
and site −40−65n. The timing formulas describe observations only.

## Backgrounds and proof

The [finite installer](../../../Rule30/MovingReelMarchFifoSeed.lean) uses
the same period-143 western background and blank east for all n
gates. All initial changes fit in sites −845(2+5n) through 23.
For an eventually periodic gate stream the infinite installation
has an eventually periodic western field shared by all four inputs.
Its period can depend on the program.

[The checker](../../../Rule30/MovingReelMarchFifo.lean) starts each pass
with 13 arm cells and 24 data cells. It verifies the western
interface and allows both eastern neighbors at every tick. Cut
masks shorten the windows to reduce proof work. The final 24 cells
must agree in every continuation. Lean checks the words and masks by
kernel reduction. The [March drive](../../../Rule30/MovingReelMarchDrive.lean)
proves that the rest of the western program is preserved exactly.

The queue has two slots. Neither its length nor the gate stream
is selected by a computed bit. An implementation of variable-length
storage with reusable access is still needed for universality.

## Replay

```sh
lake build Rule30.MovingReelMarchFifoSeed
python3 -m research moving_reel_march_fifo 678e 10 --full
python3 -m research moving_reel_march_fifo 6 01 --turns 12
python3 -m research moving_reel_march_fifo 8 11 --turns 8 --edit 4 0
python3 -m unittest discover -s tests -p test_moving_reel_march_fifo.py
```

A hex digit is the truth table in order 00, 01, 10, 11 from the
low bit up. For example, 6 is XOR, 7 is NAND, 8 is AND and e is OR.
With `--turns`, the gates repeat indefinitely and the count sets
only the replay horizon. The optional `--edit` is a separate
single-cell diagnostic for repeating AND on 11 or OR on 00.
Its arguments are the round and operand, both counted from zero.
