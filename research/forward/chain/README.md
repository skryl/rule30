# An old operand selects the next gate

A record holds four independently chosen bits `a b c d`. A fifth bit
arrives from the previous record. When it is 1 the record writes
`NAND(a,b)`. When it is 0 the record writes `OR(c,d)`. **The written
cell controls the choice at the next record.** Its distance from that
choice can be arbitrarily large.

Each sweep revisits all the old records and adds one. A finite list
of arbitrary records suffices to start an infinite run. After that
list the two gate outputs are always 0 and 1, so every new choice
inverts the previous one. Choosing the other operand in an early
record can change every subsequent write. Each record still recovers
all four of its original cells on every later sweep.

[Whole run](../../../Rule30/ForwardChain.lean) ·
[Independent inputs](../../../Rule30/ForwardChainChoice.lean) ·
[Flag intervention](../../../Rule30/ForwardChainSweep.lean) ·
[Replay](forward_chain.py)

## Follow a decision

```sh
python3 -m research forward_chain 0101 1101/20 1000
python3 -m research forward_chain 0100 1101/20 1000
```

The initial selector is 0. In the first run the first OR writes 1.
That 1 selects NAND in the second record, which writes 0. In the
second run, clearing just the first record's `d` makes the first OR
write 0. That selects OR in the second record, which writes 1.
The third record preserves whichever value it receives. All
subsequent records invert it. The two streams stay different forever.

The suffix `/20` inserts 20 three-cell groups in the second record's
outgoing wire. No other operation changes. Setting `--selector 1`
instead selects the first NAND. The two versions of `d` now give
identical choices and writes throughout.

## What is measured?

Ray `j` is physical site `t−j` at ordinary tick `t`. Number records
and sweeps from zero. Record `i` starts at ray `B(i)`, where
`B(0) = 6` and `B(i+1) = B(i) + 89 + 3g` for its gap `g`.
Every row below is an observation of Rule 30. Offsets are relative to
`B(i)`.

| Phase | Offsets | Value |
| --- | --- | --- |
| `i` | 0, 6, 30, 33 | The four old cells |
| `i` | 71 | Cleared flag |
| `i+1` | 8, 34 | NAND and OR |
| `i+4` | 4 | Incoming selector |
| `i+4` | 57, 71 | Selected answer and written flag |
| `i+5` | `71+3k` for every `0 ≤ k ≤ g` | Relayed flag |
| `i+5` | `89+3g+4` | Next selector |

Sweep `n` observes phases `0` through `n+5`. Phase `r` occurs at tick

```text
2^(B(n+2) + n² + r) − r.
```

The dates increase within and between sweeps. They depend only on
the lengths. The [clock proofs](../../../Rule30/ForwardChainClock.lean)
derive the sample rows from finite-prefix periods. No backward tick
or cell edit is required. The [machine theorem](../../../Rule30/ForwardChain.lean)
gives the observations and recovery of the whole earlier window on
every later sweep.

The two gate readings describe the values the flag selects. The
proof of causal control uses the four operands and the flag. It does
not require the intermediate readings at offsets 8 and 34 to be the
sole paths carrying the two results.

## Tests of control

* **Two ordinary runs.** At any read, vary one of the four literal
  cells while keeping all other cells in the observed prefix equal.
  The initial patch changes only between rays `B(i)` and
  `B(i)+33+2i`. All earlier rays agree at every tick. After that
  record, use automatic inverters. For any of the four positions
  there are settings of the other three bits where the writes at
  every later record differ exactly when the changed operand was
  selected. Theorems `single_input`, `selected_only` and `subsequent`
  also cover masking by equal gate values.
* **One diagnostic edit.** Change only the flag at offset 71 at
  its write date. Evolve the edited row by Rule 30. Every copy on
  the wire and the next selector now equal the substituted bit.
  All subsequent decisions through the observed prefix on every
  later sweep follow the substituted choice and the original
  remaining records. See `physical_flag`, `flag_wire` and
  `flag_control`. The two rows agree outside that one cell at
  the time of intervention.
* **Rewrite four cells.** Replacing the four raw data cells at
  their read phase, then running normally, agrees at every future
  tick on the observed prefix with the corresponding ordinary
  input changed from the start. See
  [changed_evolution](../../../Rule30/ForwardChainRewrite.lean).

## Why the chain closes

In ray coordinates the ordinary tick is
`H(x)[j] = x[j] XOR (x[j−1] OR x[j−2])`, with missing neighbors 0.
Solving for `x` in increasing ray order gives a scan `T`.
The checkpoints reproduce powers of `T` on the relevant finite
prefixes. An incoming carry records the previous two output cells,
with 01 and 11 equivalent. Write 0, 1 and 2 for 00, 10 and 01.

The first six cells in increasing ray order are `100110` or `010011`
for initial selector 0 or 1. Each record, at its read phase, has
the following layout.

```text
a00000b10010000001000000100000c11d0000100000010100000000110
010001001100
1 + 3g zero cells
00111000000101100
```

The [local circuit](../../../Rule30/ForwardChainCore.lean) takes five
consecutive scan carries `(0,0,2,s,u)`, where `s` is the selector
and `u` is unrestricted. After 71 rays the carries are
`(0,0,0,2z,0)` for the chosen answer `z`. After the zero run they
are `(0,0,0,2z,2v)`, where `v=z` in the ordinary case and `v` is
the replacement in the diagnostic. The final 17 bits deliver
`(0,0,0,2,v)`. Thus one scan later the next record starts with
`(0,0,2,v,u')`. The [handoff](../../../Rule30/ForwardChainHandoff.lean)
also preserves the entire unread suffix.

The [initial stock](../../../Rule30/ForwardChainStock.lean) concatenates the
first packet with `H` applied to the rest of the stock. This recursive
description fixes every finite prefix. The constant default stock
`D` therefore satisfies `D[89+j] = H(D)[j]`. Equal windows of
91 bits have equal continuations. A repeated window occurs by
`2^91`, giving an effective fixed periodic left background. Beyond
the finite command list a computable shift aligns its phase. The
right background is zero.
[Period proof](../../../Rule30/ForwardChainDefaults.lean) ·
[Encoding](../../../Rule30/ForwardChainEncoding.lean)

## Scope and verification

This implements a one-bit computation over increasing prefixes.
There is no limit on the number of later choices that an early
operand can influence. The order of visits remains prescribed and
the state carried between records is one bit. A general controller
that can address and rewrite growing memory remains open, as does a
fixed halting detector for such a controller.

```sh
lake build Rule30.ForwardChain
python3 -m unittest discover -s tests -p test_forward_chain.py
g++ -O3 -std=c++17 -march=native tests/native/forward_chain_replay.cpp -o /tmp/chain
/tmp/chain
/tmp/chain --direct
```

The independent C++ replay checks all 512 assignments of the initial
selector and two records for 16 pairs of gap lengths, then both possible
flag substitutions. It reconstructs checkpoints by solving the forward
equation and also runs literal forward ticks on a closed prefix.
The default direct check matches the first 80 rays over `2^28` ticks.
The longer `--direct` run matches all six checkpoint rows on the first
100 rays, including the next selector at ray 99, over
`2^36 = 68,719,476,736` ordinary ticks. Both use initial selector 1
and first record `1100`. These finite checks use shorter return times
for this particular prefix. The proof for all programs uses the
uniform clock above.
