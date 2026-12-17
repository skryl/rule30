# A three-cell queue with a Rule 110 head

Three independent data cells are now available **at the same tick**.
A short producer computes NOR and two inversions on four initial bits.
All eight triples occur on one common program. The next instruction can
use those three actual answers as inputs to the Rule 110 table. No
intervention or decoding is needed.

```sh
python -m research forward_loom_braid_beam110 0000 RULE1 RULE0 NAND1
python -m research forward_loom_braid_beam110 0000 RULE1 --replace 0--
python -m research forward_loom_braid_beam110 001 SHIFT1 SHIFT1 SHIFT0 RULE0
python -m unittest discover -s tests -p 'test_forward_loom_braid_beam110.py'
```

A four-bit start U,V,X,Y produces the raw cells
`(NOR(U,V), NOT X, NOT Y)` at tick 1. For 0000, sites 11, 7 and 1
all read one. At tick 18, site −2 gives the Rule 110 answer zero.
Individually changing any of the three tick-1 cells makes that answer
one, and every substitution gives the correct later program.

A three-bit start sets A,B,C directly at tick 0. Every instruction
accepts the three current physical cells and one new tail bit d
specified by the instruction. Each moves 13 sites west in 17 ticks.

| Operation | Next triple | Word for d=0 | Word for d=1 |
| --- | --- | ---: | ---: |
| SHIFT | B,C,d | 835508680 | 835508683 |
| NOT | NOT B,C,d | 994189560 | 994189562 |
| AND | B AND C,C,d | 2497794 | 2497793 |
| NAND | B NAND C,C,d | 2576821 | 2576823 |
| RULE | Rule110(A,B,C),C,d | 1034054666 | 1034054665 |

Three consecutive shifts install their three tail bits in order,
irrespective of the previous state. RULE can then consume all three.
Alternately, another RULE consumes the previous answer in A, the old C
in B, and the new tail in C. This is a bounded moving queue. The initial
producer gives three genuinely computed values, while subsequent
instructions still require a preloaded tail. A source of arbitrary
computed tail bits and unbounded storage remain open.

## Install the board

At turn k the three sites are J+11, J+7 and J+1 where J=−13k. The
tick is 17k for direct starts and 17k+1 with the producer. At a direct
start install `16+2048*A+128*B+2*C` in 12 cells at site 0, low bit
first. With a producer install `1974+2048*U+4096*V+64*X+Y` in 13
cells at site 0.

Start y at zero. For a producer first apply a one-bit command word one
for one tick. Each subsequent command consumes 30 bits and takes 17
ticks. For each command q of width w and duration t, update
`y = _evolve((y << w) | q, t)`. If W and D are the total width and
time, install `preload(word(y, W), D, (0,), "auto")` at −W through −1.
Both exteriors are free.

## Proof map

The Lean namespace `Rule30.ForwardLoom.Braid.Beam110` contains the
following results in the files `Rule30/ForwardLoomBraidBeam110*.lean`.

- `Gate` and `Turn` verify both formats, every command, independent
  replacement of the three simultaneous cells, and western guards.
- `Series` and `Period` establish arbitrary streams, continuation
  after replacement, finite installation, and a periodic western tail
  for eventually periodic commands. Its period may depend on the stream.
- `Feed` proves `Plan.allEight`, `Plan.first`, `Plan.queue` and
  `Plan.ruleAfterQueue`. The inputs of the first Rule 110 operation
  are actual output cells of the preceding NOR and two inverters.

This result does not establish a universal machine or a universal
physical halt signal.
