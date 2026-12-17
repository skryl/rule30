# A regenerated NOR selector on the original Bobbin

The five appendants stay `10000,00100,01000,0,00110`. For any finite
array of input pairs, one fixed command per cell per sweep reads the NOR
of that pair. A later fixed command reads a high on **all four** inputs.
Follow the last high of this later command's appendant. It reaches the
next selector exactly for the high NOR. Its phase is three exactly for
the high NOR too. This includes the link from the fourth sweep back
to the first and continues indefinitely.

The dependence is causal. Clearing a generated high NOR when it reaches
the head, preserving the rest of the queue and the command phase, moves
that same later writer's high one command earlier to phase two. The next
selector then reads zero. This holds for any chosen sweep of any chosen
`00` cell. Each intervention tests one link separately.

## Initial tape

Use the four fixed plates `W[0..3]` from [Gear](../gear/README.md).
They are generated explicitly in `forward_loom_bobbin_gear.py`. Write
`D = W[0] W[3] W[2] W[1]`, `Y = 00100`, `O = 00000`. Set `L(0)=Y`,
`L(1)=O`, `R(0)=O`, `R(1)=Y`. For each pair `a b` install

```
L(a)^1094  L(b)^361  D  R(a)^1094  R(b)^361
```

Concatenate those words and finish with `W[0] W[3] W[2]`. Each input
controls its own two banks. Flipping the first input changes exactly
2,188 bits and flipping the second changes 722 disjoint bits. Both
operands are repeated, and each has complementary banks. Installation
never needs the sum, NOR or positions of future writes.

## Invariant and delivery

The first sweep consumes all 24,760 bits per cell and the 7,659-bit
trailer. Then stages cycle through `1,2,3,0`. At stage `i`, add `i`
modulo four to each plate index in the initial tape and replace every
initial `Y` bank by repetitions of `[00100,01000,10000,01000][i]`.
Replace every initial `O` bank by the empty word. This gives the
**whole** current tape. Each cell now has 17,485 bits. For `n` cells,
four sweeps take `69940*n+30630` commands. Both the shape and the
phase of the next generation follow by executing the source on the
current generation.

All offsets below are zero-based binary commands within a cell.
The final column is the offset inside the writer's actual appendant.

| Stage | Start phase | Trailer length | Selector | Writer | Appendant | Tracked high |
|---|---|---|---|---|---|---|
| 0 | 0 | 7659 | 7943 | 8075 | 10000 | 0 |
| 1 | 4 | 7698 | 7964 | 8005 | 00110 | 3 |
| 2 | 2 | 7673 | 7931 | 7947 | 00110 | 3 |
| 3 | 0 | 7600 | 7903 | 7910 | 10000 | 0 |

The last high arrives at these offsets in the **next** cell image.

| From stage | 00 | 01 | 10 | 11 |
|---|---|---|---|---|
| 0 | 7964 | 8016 | 8063 | 8063 |
| 1 | 7931 | 7970 | 7958 | 7952 |
| 2 | 7903 | 7960 | 7840 | 7877 |
| 3 | 7943 | 7974 | 7999 | 7921 |

Each selector is in phase three. A high appends one zero, while a
low appends nothing. Clearing a high therefore shortens the prefix
before the writer's packet by exactly one bit. In both kinds of
packets the bit immediately following the tracked high is low.
This explains the high at phase two and the low at the nominal
selector after the intervention.

## Verification and scope

Import `Rule30.ForwardLoomBobbinRingResult`. In namespace
`Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring`:

* `independent` gives the exact initial frame. `runs`, `lap` and
  `live` give the whole-tape recurrence and perpetual nonemptiness.
* `chain l r c n` works with arbitrary neighboring arrays `l`, `r`,
  either operand value and any generated sweep number `n`.
  `Link.packet` exhibits the queue before and after the appendant
  and when the previous generation finishes. `Link.enters` and
  `Link.phaseBy` give the two equivalences.
* `fault` quantifies over every same-phase continuation with just
  the head cleared. `restart` also supplies such a continuation.

```sh
python -m research forward_loom_bobbin_ring 00011011 --sweeps 8
python -m research forward_loom_bobbin_ring 110001 --sweeps 4 --erase 1
python -m unittest discover -s tests -p 'test_forward_loom_bobbin_ring.py'
```

The replay records each append position directly from the queue
length at that pop. The two inputs stay fixed on the surviving
orbit. The theorem does not implement a changing program, exchange
results between cells or supply a halt signal. It is a source
result, with no claim of a physical Rule 30 alarm.
