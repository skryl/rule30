# A computed selector that feeds the next crossing forever

[Watch four encounters](https://rule30.computer/#circuits?demo=programs&mode=chain&word=01)

Two adjacent cells at sites 17 and 18 hold U and V. At tick 11,
site 11 contains S = (NOT U) AND V. This bit determines which
receiver reads the first command. Its output selects a receiver at
the next command. **One initial row runs this chain forever** on
a fixed periodic left background and a blank right background.
Changing either operand changes at most one initial cell.

[Replay the chain](selector_chain.py) · [Read the proof](../../../Rule30/Crossing/Infinite.lean)

Each command occupies a different part of the initial row. At every
stage the source writes three times if S is 0 and four times if S is 1.
The receiver then reads the last write. Its low bit becomes the result
of the stage. Only the initial row is supplied. The regular run has
no edits.

```sh
python3 -m research selector_chain 11 --links 3 --diagnostics
python3 -m research selector_chain 01 --links 3 --diagnostics
```

The number of links specifies how much to display. The two rows
differ only at site 17. The timing and result change at
every command.

| Stage | Writes for 11 | Read tick | Result 0 at tick, site | Writes for 01 | Read tick | Result 1 at tick, site |
| ---: | --- | ---: | --- | --- | ---: | --- |
| 0 | 010 | 59 | 63, −15 | 0101 | 75 | 79, 1 |
| 1 | 010 | 137 | 141, −55 | 0101 | 153 | 157, −39 |
| 2 | 010 | 215 | 219, −95 | 0101 | 231 | 235, −79 |
| 3 | 010 | 293 | 297, −135 | 0101 | 309 | 313, −119 |

### Does one result affect the next?

Yes. Choose any stage with a successor and change just its low
result in a diagnostic copy. The next result, sampled 78 ticks later
and 40 sites to the left, is reversed. This works for either path.
The edit switches off the next active marker. The program cells
farther left still have their ordinary values. This test covers the
next observation after an edit. It makes no assumption that the
altered row remains a valid machine indefinitely.

### What connects two crossings?

Use the [single selector](../addressing/README.md) with C = 1, A = 0 and
base delay 1. In coordinates y = x − t, place the selector at y = 0.
The first 5 cells `01101` activate the nearby receiver. The other
case needs 24 cells of `1110` followed by `01101`. It activates a
more distant receiver.

The command starts at y = −78. Its initial mode is 1. Poll
y = −72 every 16 ticks from the start of a stage. The first 1 there
marks arrival, 48 or 64 ticks into the stage. Four ticks later,
y = −78 holds the selected result.

At the 52-tick point, 40 cells at y = −118 through −79 spell

```text
1001011011010110110100010001100100111100
```

These cells are prepared at initialization by inverting successive
Rule 30 cones from right to left. The new selector is at y = −118
at tick 78. The nearby result takes 26 ticks to reach its new marker.
The later result takes 10 ticks to reach its marker at y = −94,
24 sites past that selector. From here the same local conditions
hold again. The next stage uses this restored marker.

### Why the left tail is periodic

Start with the finite chain for n links, extending from −118(n+1)
through 37. Both tails are zero. Increasing n leaves all previously
used cells unchanged. Consequently the chains are restrictions of
a single infinite row. The compiler takes n alone to prepare all
cells except U and V. It never computes the selector.

Let X(y,t) denote the bit at physical site y+t on tick t. Every
stage advances the remaining left program by exactly 118 cells in
78 ticks. In particular, for every negative i,

    X(i−118, 89) = X(i, 11).

This equality determines a finite rule for generating the left tail.
Set j = i−118. The 178 initial sites j+1 through j+178 determine the
right side, whose light cone covers j+118 through j+140. They also
determine the left side up to XOR with the initial bit at j. The
unique choice for that bit extends the background one cell left.

There are at most 2¹⁷⁸ different 178-cell windows, so one must repeat.
From the first repeated window the same choices continue forever.
The proof gives a bound on the period and the nonperiodic part. It
does not identify the shortest period. The generator in
[selector_chain.py](selector_chain.py) uses this recurrence. Use
`--finite` to check a prefix independently with the finite compiler.

### What the result establishes

For every k starting at 0, read tick 63+78k+16S at physical site
−15−40k+16S. The cell equals S. The detector distinguishes both
paths without knowing S in advance. A physical register carries this
one bit through indefinitely many data-dependent reads. The stages
repeat the same operation. A universal construction would still need
access to growing writable storage and a reliable halt report.

| Lean file | What is proved |
| --- | --- |
| [Strip.lean](../../../Rule30/Crossing/Strip.lean) | An output and its entire left exterior are independent of arbitrary continuations |
| [Connect.lean](../../../Rule30/Crossing/Connect.lean) | Each selected result produces a new marker and a one-cell edit disables it |
| [Chain.lean](../../../Rule30/Crossing/Chain.lean) | Two direct inputs, blank tails, all outputs on one orbit and a response to every link edit |
| [Encounter.lean](../../../Rule30/Crossing/Encounter.lean) | The physical selector, writes, detector, command and result for each crossing |
| [Infinite.lean](../../../Rule30/Crossing/Infinite.lean) | One fixed initial row for all stages, including every write, encounter, result and causal test |
| [Tail.lean](../../../Rule30/Crossing/Tail.lean) | Fixed periodic tails for all four inputs, and a general periodicity lemma for translated half-rows |

```sh
lake build Rule30.Crossing.Tail
python3 -m unittest discover -s tests -p test_selector_chain.py -v
```
