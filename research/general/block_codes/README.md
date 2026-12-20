# When can blocks act as memory cells?

Suppose we want a long line of identical memory cells. Each cell occupies
$m$ ordinary sites. It should hold a symbol, accept an update from its
neighbours and be ready for the next update after $p>0$ ticks. The
block boundaries can move by an integer $s$ after each update.

Two different problems arise. Can we give every raw block a label and
let several blocks stand for the same symbol? If we choose a smaller
set of legal blocks instead, can every arrangement of them be rewritten
as another legal arrangement? The following results put limits on
both designs. They leave universality open.

## A decoder defined on every block

**[Total decoder theorem](../../../Rule30/BlockFactor.lean).** Split the
entire row into disjoint $m$-bit blocks. Give each block a label. Suppose
any two rows with identical label sequences still have identical label
sequences after $p$ ticks on the grid shifted by $s$. Then either the
label is constant or it distinguishes all $2^m$ blocks.

This works for every width, interval and signed shift. The proposed
update of the labels may depend on the entire old label sequence.
For example, a two-bit cell with one logical bit and one ignored bit
cannot obey an exact deterministic update on every row.

The theorem does allow encodings with invalid words, constraints between
neighbours, overlapping windows or a test restricted to reachable rows.
A finite controller isolated by a special background need not satisfy
the hypothesis.

[The generalization to sixteen rules](SIXTEEN.md) also handles every
nonlinear elementary rule permutive in either outer input.
These are the four symmetry classes of 30, 45, 106 and 154 left
unresolved by the original search of Israeli and Goldenfeld.
The [prior-art discussion](SIXTEEN.md#prior-proofs-and-the-scope-of-this-implementation)
credits Cappallo’s earlier Rule 30 proof and the announced extension.
[The classification](../../../Rule30/CoarseClassification.lean)
also proves that each remaining elementary rule has a nonconstant
binary projection of width two through nine in the ordinary model.

## An alphabet with a blank block

Now choose an alphabet of legal $m$-bit blocks. Allow every concatenation,
including the all-blank array. The alphabet contains both $0^m$ and at
least one other word. Require that the raw output of an update consists
entirely of legal blocks. No particular interpretation of the symbols
is assumed.

**[Exact width of a two-word tiling](BLANK_WIDTH.md).** From one high
at tick zero, every positive tick t needs a block at least 2t+1
cells wide if the only legal blocks are a blank and one other word
of width above one. This is the full span. From any seed with a
westernmost high, bounded-width tilings [disappear](../../../Rule30/BlankCodeFinite.lean)
even if the code and alignment can change each time. The
[earlier comparison proof](BLANK_GAPS.md) gives explicit restrictions
on the clock phase independent of the eastern tail.

**[Matching-clock proof](BLANK_PAIR.md).** For exactly two legal words
on the stationary grid with $p=m$, closure is impossible for every
$m>1$. This includes every multiple of 32. Try any nonblank word
alongside the blank. One of the eight possible triples always fails.

**Earlier and stronger closure result.** [Cappallo’s white-block
theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/724)
settles the case of a freely concatenable alphabet containing a
blank and at least one other word. Closure forces all words, including
at clocks divisible by 32. For a positive duration p and offset s,
iterate m times to restore the grid and regroup p old tiles as a
single mp-bit tile. The equal-scale result then applies. The
restricted-clock theorem below is an alternative constructive proof.

**[Free concatenation theorem](../../../Rule30/BlockAlphabet.lean).**
If there is a positive $n$ such that

$$
 m \mid n(p-s) \qquad\text{and}\qquad 32 \nmid np,
$$

then **every** $m$-bit word must be legal.

- For $s=p$, take $n=1$. This covers all widths whenever $32$ does
  not divide the tick interval.
- For a stationary grid, take $n=m/\gcd(m,p)$. This covers every
  case in which neither $m$ nor $p$ is divisible by 32.
- For any signed shift, $n=m$ works whenever $32$ does not divide $mp$.

The number 32 marks the limit of this particular method. An
alphabet without the all-zero word can behave quite differently.
[Cappallo’s six-symbol example](https://github.com/WolframInstitute/Rule30PrizeKit/pull/616)
emulates a shift with 48-cell words. There are
[recurring records](../../quad/hidden/README.md) on a nonblank background.

### One small failure

Let the two legal words be `000` and `101`. One tick later, on the
grid moving east at one site per tick, the first word becomes `011`.

```text
tick 0        0 0 0 | 1 0 1
tick 1          0 1 1 | …
                └───┘
              illegal word
```

Only the first five input sites are needed. Each output uses the
three sites above it, taking the left bit XOR the OR of the other two.

```sh
python3 -m research block_codes --tiles 000 101 --ticks 1
```

This small checker enumerates neighbouring words. The two theorems
have no upper bound on the block width.

## Proof of the decoder theorem

In the eastward frame the raw bit on ray $j$ at tick $t$ is
$x_t(j)=\mathrm{row}_t(j+t)$. Thus

$$
 x_{t+1}(j)=x_t(j)\mathbin{\mathrm{XOR}}(x_t(j+1)\mathbin{\mathrm{OR}}x_t(j+2)).
$$

Repeat the update $m$ times. The proposed grid and this frame now
differ by a whole number of blocks. The same holds at all multiples of
$pm$.

1. **Expose the strip.** Reading one block from east to west, the
   input on its eastern side determines a permutation of the block.
   Each bit is XORed with a function of earlier bits. Agreement of
   labels must survive every physical eastern input. Finite order of
   the permutation gives the converse too.
2. **Vary a control.** After $t$ blank contacts a single 1 placed at
   site $2t+1$ or $2t+2$ to the east gives either of the two other
   effective contacts. The later controls can change. Working backwards
   through a fixed duration cancels their effect on equality of labels.
   [BlockTrace](../../../Rule30/BlockTrace.lean) proves that equality
   survives all formal control lists of that duration. This argument
   compares different legal rows. It does not install arbitrary controls
   in one autonomous run.
3. **Force a forgotten bit.** The [strip compiler](../../../Rule30/TransitFullGate.lean)
   supplies individual flips and controlled flips in durations divisible
   by $2^m$. Padding with blank contacts makes the total a multiple
   of $pm$. If two equally labelled blocks differ before their last
   bit, flip the last bit using a bit on which they differ. This
   changes only one member of the pair. Hence some label ignores
   a single change of the last bit. Translations by XOR show that
   all labels ignore that bit. [BlockLabels](../../../Rule30/BlockLabels.lean)
   proves both steps.
4. **Cross the boundary.** Change that westernmost bit in the block
   immediately to the east. Its neighbour on the west sees the change
   whenever the next ray to the east is zero. At any positive duration
   the count can be made odd. If necessary place one more common
   1 so that the next ray changes only on the final contact. Thus a
   pair with equal labels can differ at the easternmost bit. The same
   controlled flips now force loss of every other bit. The label is
   constant.

## Proof of the free concatenation theorem

After $n$ updates, reindex the blocks so the grid moves east at speed
one. It suffices to consider arrays blank east of a chosen endpoint.
Every finite prefix on that side returns with a period dividing a
power of two. Therefore if the grid accepts an interval $2^h q$ for
odd $q$, it accepts $2^h$ itself. For a given finite prefix choose a
multiple of $q$ congruent to one modulo its period. Each individual
block has a finite validity check.

Take one nonblank tile surrounded by blank tiles. Put a cut far to
its west. At any visit the eastern half determines an action on the
western side. Free concatenation allows that same action on **any**
legal west, since we can join the two sides and apply a legal update.
This reasoning concerns closure of a set of rows. It gives no device
for feeding a new boundary to a running computation.

A switch at index $i$ is a sequence of such actions which, on some
test value, changes bit $i$ and leaves bits $0$ through $i-1$
unchanged. Test values need not be legal. The triangular update makes
the change independent of the old target and all subsequent bits.
Given switches for each index, one obtains all finite patterns by
induction. Route the earlier bits to the required test prefix, choose
whether to use its switch, then route the prefix to its desired value.
The last routing preserves the distinction between the two target
values. [BlockCut](../../../Rule30/BlockCut.lean) proves the induction.

For an interval of one tick a blank exterior supplies every switch
except the first. The first 1 arriving from the east supplies that
one. For the four other intervals, start with one set bit next to a
blank exterior. The first changed index after the interval is $d$.
Moving the initial bit back $i$ cells supplies a switch at $d+i$.

| Ticks | First changed index $d$ | Edge phases | Arrival offsets | Checked switches below $d$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 8 | 4 | 96 |
| 4 | 4 | 8 | 8 | 256 |
| 8 | 6 | 8 | 16 | 768 |
| 16 | 7 | 8 | 32 | 1,792 |

[BlockPalette](../../../Rule30/BlockPalette.lean) places the first
320 cells of any sufficiently old advancing left edge in a list of
eight words. A high western neighbour removes a difference between
two values. After eight ticks only three exceptional positions need
an additional choice, at offsets 3, 8 and 29. Each alternative has
a matching word in the list. Induction extends the covered width
one cell at a time.

[BlockPulse](../../../Rule30/BlockPulse.lean) relates the split
register and exterior to ordinary Rule 30. [BlockSwitch](../../../Rule30/BlockSwitch.lean)
checks that each short switch uses at most two of the permitted
actions. [BlockSurvey](../../../Rule30/BlockSurvey.lean) contains
the witnesses. [BlockCoverage](../../../Rule30/BlockCoverage.lean)
aligns the advancing edge with the chosen cut. A cut more than
81,920 sites west of the first 1 works for all four clocks.
Hence the set of legal blocks there contains every possible bit string.

## Reproduce the checks

```sh
python3 -m research block_codes --check
python3 -m unittest tests.python.general.test_block_codes
lake build Rule30.BlockFactor Rule30.BlockAlphabet
```

The [search](block_codes.py) regenerates the Lean data byte for byte.
The [tests](../../../tests/python/general/test_block_codes.py) also
compare the two sides of the cut with a separate ordinary Rule 30
implementation. The Lean proof checks every certificate entry and
the extension to arbitrary block lengths without relying on Python.
