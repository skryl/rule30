# II. Signals and feedback

[Reading guide](../README.md#reading-guide) · [Paper, p. 16](https://rule30.computer/rule30-computer.pdf#page=16) · [Interactive circuits](https://rule30.computer/#circuits)

## Transporting and copying bits

**[Two copies from a finite seed](../research/general/counter/README.md).** A single 1 on a blank
background generates clocks with unbounded periods at its left edge.
They form a counter of any requested precision. Lean verifies a finite
encoder that sends the same input in both directions, with independent
readers at every tick. The spacing grows very quickly. Run `make clock_fast`
and `python3 -m research fanout 0110 --ticks 215` for a four-bit demonstration.

**[An exact data channel](#a-moving-tape).** Rule 30 transports arbitrary
binary messages without distortion on a fixed, nonalternating periodic
background. Three nine-cell patterns read 0, 1 or blank every 48 ticks.
Lean verifies the full unread tape and silence between samples for every
input and every time. The channel is a shift. A universal construction
would also need a way to process and rewrite the arriving data.

**[A persistent NAND output](../research/project/proof_plan/README.md#left-moving-signals-and-a-nand-gate).**
On a different period-28 background, two single-cell inputs give AND
at tick 4 and NAND at tick 7. Lean proves the NAND output remains
readable every four ticks as it moves left. The register uses this carrier for output.

## A moving tape

```sh
python3 -m research wire 01011010
make wire_fast
python3 -m research wire --search --threads 4
```

The demo reports the eight bits on ticks 0 through 336, then blank at
tick 384. The search rediscovers two words that can be concatenated in
any order. Let `A = 00001000111000` and `B = 00001000111000111111`.

| Symbol | 48-cell word | Pattern at sites 26–34 |
| --- | --- | --- |
| 0 | AAB | `000000100` |
| 1 | ABA | `001111110` |
| Blank | BAA | `001110000` |

The input is stored right to left, with the first symbol starting at
site zero. Both ends repeat the blank word in physical order. Every
twelve ticks each tile returns exactly twelve sites farther right.
This implies unbounded transport across every join. At tick `48*n`,
the bit `k` slots to the left of the reader is input bit `n+k`, or a
blank after the end. See [the verification](../research/project/proof_plan/README.md#transport-before-rewriting).

## Gates on moving data

**[Moving registers](../research/moving/overview/README.md).** A five-cell register supports two
different instructions, giving eight reversible transformations. Two
other encodings load three independent bits. One shows the sum and carry
of a half-adder. The other applies a Toffoli gate every four ticks,
flipping the target if both controls are 1. The controls stay fixed.

**[A reversible three-bit router](../research/general/routing_load/README.md).** A Toffoli gate
with two negative controls loads three independent input cells. Two
commands then generate exactly 192 permutations of the three-bit value.

**[Gates with many inputs](../research/general/pulses/README.md).** Any finite number of physical
switches can control a toggle. A series of these stages passes the
result of each operation to the next. The general timing bounds are large.

**[A return path into every gate](../research/forward/overview/README.md).** Each command copies a
bit, writes its complement to the right, then reads it back. A different
bit on any leg changes the operand delivered to the remaining program.
Two independent fields select the next value. A [parallel array](../research/general/clock_tiles/README.md)
also produces every binary gate in each tile every 17 ticks. A separate
link carries one NAND into a second after an arbitrary number of delays.

```sh
python3 -m research ruler 8
python3 -m research selector_chain 01 --diagnostics
python3 -m research programmable 88 11000
python3 -m research forward_gate 111011 --initial 1 --flip 1 write
```

## Feedback and reset

**Can a bit come back and affect a later write?** Yes. A separate
[one-bit loop](../research/general/loop/README.md) loads one of two data bits, writes it inverted,
rereads it at the original site and moves one cell left every three ticks.
Lean proves it repeats forever, even with an arbitrary right continuation.
Its automatic operation after the load is inversion.

In the
[feedback experiment](../research/general/feedback/README.md), two- and three-bit queues do this for
three rotations on one Rule 30 orbit, with every bit read at a fixed cell.
A four-bit version uses the XOR of two cells per bit. Lean checks all
starting states and the effects of flipping a write or a later read in
diagnostic copies. The templates were fitted to a finite horizon. Each fails
on the very next update for the all-zero input. The [research plan](../research/project/proof_plan/README.md)
explains the missing step of keeping the queue working indefinitely.

**What would a longer queue buy us?** Even a perfect implementation of
this particular NAND update would cycle in at most $2n+1$ steps once it
settles, for $n$ queue bits. [Four proved limits](../research/general/bounds/README.md) explain why
we also study new update rules, moving readers and less restrictive ways
to encode a tape.

**[A stored bit survives both register resets](https://rule30.computer/#circuits?demo=growth&mode=vault&t=1496).**
In another layout the same 42 cells relative to the moving register
return to a fixed pattern. A [side bit](../research/watch/vault/README.md) survives,
enters the next AND and receives its complement. This loop can repeat
indefinitely with a fixed amount of working memory. A universal
construction still needs the ability to use growing memory.

**What happens when a command changes?** The [NAND store](../research/general/nand_store/README.md)
needs at most `6m + 1` initial cells for `m` commands. Flip one command at
its time of use in a diagnostic copy. On the next pass the machine reads
the changed command, preserves every other command and recomputes the
affected results. Run `python3 -m research nand_store 11111 --write 2 0 --replay`
to see both passes.

---

Next · [III. Memory and writes](memory.md)
