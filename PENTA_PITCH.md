# Pitch uses one timing rule for every child

[Triad](PENTA_TRIAD.md) needs one XOR register and up to three new
tokens for each old one. [Tern](PENTA_TERN.md) feeds multiple copies
of each bit back at many different delays. Pitch instead uses the
**position** of a high to identify the token. It needs one incoming
bit per slot. Each output cell supplies at most one future input, and
the whole machine shares one affine address law.

**Scope.** Lean checks the five-phase slot on raw Rule 30 cells, the
selection of its outputs, and the addresses. The sparse Python replay
iterates whole generations. Connecting those slots requires delayed
transport. No unassisted Rule 30 return or stationary halt detector
is established here.

## Geometry

Let M be the number of Triad tokens. Use R = 5M + 6 positions.
A token at index a has position 5a, counting from zero. An occupied
slot j has its token at position j mod R. Slots with a zero input are
blank. Each input token initially gets a separate group of R slots.
The total number N of initial slots is a positive multiple of R.

A slot lasts D = 20R blocks, each 39 ticks and 18 sites west. Only its
first block takes a bit. Number the blocks globally from zero. A
selected sample at block k goes to **slot k+N**, so its destination
block is exactly

    m = D(k+N)

Read at tick 39k+8 on site −18k−1. Admit at tick 39m on site −18m−1.
The [address proof](Rule30/PentaPitchAddress.lean) gives strict time
order and collision freedom.


## What one high does

[Capture](Rule30/PentaPitchCapture.lean) uses the incoming command b
once, followed by lows through the first 15R blocks. At the slot
boundary the packet phase equals q, either 0 or 1. The two choices
of b give four distinct phases. For the early part of the slot,
every sample at local block h with h mod 5 equal to 4 detects
b AND NOT q. Every sample at residue 2 detects b AND q.

The possible input label is fixed by the slot position. For each
hypothetical phase r and each child i in 0,1,2 produced by that
label under r, let z be the child's position. Enable the sample at

    h = (5i + column(r))R + z
    column(0) = 4
    column(1) = 2

Here R mod 5 is one and z mod 5 is zero. Thus the [test](Rule30/PentaPitchEmit.lean)
uses the correct phase, and the destination slot has position z.
These enabled samples are fixed in advance. The phase and input bit
determine which samples go high. The halt test uses block 4 on
eligible input positions.

The remaining 5R blocks [close the slot](Rule30/PentaPitchClose.lean).
A fixed register map merges the four possibilities into q XOR
(b AND toggle), followed by identity operations for alignment.
Neither the register map nor the sampling positions require a
second look at b.


## Replay

```sh
make preload_fast orbit_fast
python penta_pitch.py --x 1
python -m unittest discover -s tests -p test_penta_pitch.py -v
```

The transfer program has 414 tokens, R = 2076 and D = 41520. Starting
with X = 1 and Y = 0 the first reports occur on generation 9. The
sparse replay skips the rapidly growing blank intervals. Tests check
the exact full cone for every combination of carry, input and toggle
at R = 6 and 11. The address tests cover all labels of a five-instruction
table and compare full generations with the separate Triad interpreter.
