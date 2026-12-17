# One Rule 30 register follows the shift of a generated Track tape

For one fixed [eight-phase tag system](../../../Rule30/DoubleRelayBobbinTrack.lean)
and every finite binary word, each input bit controls the displacement of
a train of markers on the next tape. The displacement decides whether
**all the markers survive or all are lost**. Every bit can change the
answer. The surviving branch enters a nonempty cycle.

An ordinary Rule 30 row accumulates the shift one input bit at a time.
Its live register equals a literal generated tag bit after two complete
generations. The [site-2 detector](../weft_pulse/README.md) reports exactly
when the tag system empties, at any input width. It looks for zero now
and twelve ticks earlier at the same site. It runs from initialization
without a command counter or timing input.

## Source construction

Use `P = 00100` and start with control 1. Write n for the input width,
E for `2^(floor(log2 n)+2)`, using E=4 at zero, and m for the number
of ones. Only n and the literal bits are needed for installation.
The [frame](../../../Rule30/CopperSpindleFrame.lean) concatenates three parts.

* A zero, five copies of b000 for each b in order, then
  `16E − 15 − 20n` zeros.
* 8E copies of 1000.
* A zero, five copies of b000 for each complemented bit in order, then
  `304E + 15 − 40n` zeros.

Insert a zero before each symbol and one at the end. In the first sweep
the machine selects the odd positions, writing 0 for zero and P for one.
Each five-copy block now occupies 20 or 40 cells. The mirrored blocks
keep the total length at `384E + 2`, independent of m. Every one in
the two variable panels lies at an odd index.

The next [selection](../../../Rule30/CopperSpindleSelection.lean) reads
`8i + 4`. It misses both variable panels. Each 1000 has become
00100000. The first such block starts at `16E − 14 + 20m`, so the
selected train is all high exactly when m is even. Even the fixed
index `48E + 4` sees this answer. On the actual binary cyclic tag
tape, bit `8(48E + 4) + 1` after
`32(352E + 2 − 20n) + 20 + 8(384E + 2)` commands equals that bit
by [Tap](../../../Rule30/CopperSpindleTap.lean).

When m is odd the fourth sweep leaves only zeros. For even m the fourth
sweep leaves a tape of length 80E with 8E copies of P starting at
`2E − 2 + 5(m/2)`. The next selection reads position 32E, always at
offset two of P. The machine returns to P, which repeats every two
sweeps. [Source](../../../Rule30/CopperSpindleSource.lean) proves both outcomes
and the exact exhaustion criterion.

## Physical register

The [installation](../../../Rule30/CopperSpindleProgram.lean) uses one
[Weft](../weft/README.md) command per input bit and a final inversion.
Each initial Rule 30 site can depend on at most one input bit. With
`N(0)=0` and `N(k+1)=23N(k)+4`, the cell

```
site 12 + 2717 N(n+1) − 39 N(k) at tick 78 N(k)
```

holds the shift parity after k bits, high for even. At k=n it equals
the generated binary tag bit above. The closing operation consumes that
value. The first alarm occurs at `5434 N(n+1) + 15` on the exhausting
branch and never on the surviving one.

On a **diagnostic copy**, flip this one live cell after any nonempty
prefix, including the entire input. [Board](../../../Rule30/CopperSpindleBoard.lean)
proves that the next register read is reversed. [Result](../../../Rule30/CopperSpindleResult.lean)
proves the final response is reversed as well, regardless of the suffix.
The ordinary computation makes no edits.

| Input | Generated bit after 56804 commands | Alarm | Alarm after editing tick 312 |
| --- | --- | --- | --- |
| 0 | 1 | never | 521679 |
| 1 | 0 | 521679 | never |

```sh
python3 -m research copper_spindle 0 --stationary
python3 -m research copper_spindle 0 --stationary --edit 1
python3 -m unittest discover -s tests -p 'test_copper_spindle.py'
lake build Rule30.CopperSpindleResult
```

The numerical replay covers finite light cones. The Lean theorem covers
all times. The physical computation carries a one-bit projection of
this family. It still needs a way to represent and reuse general
generated words. Its instruction count is fixed by input width and its
spacing grows exponentially. This does not prove universality.
