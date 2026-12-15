# Timing Duel from three separate weights

[The Duel construction](FORWARD_LOOM_DUEL.md) places its tap at
the fourth bit of the first generated frame. Its original timing
formula uses the tape that will be present at that launch.
`Rule30.ForwardLoom.Weights.code` constructs **the same initial row**
on the entire displayed family, using a sum derived directly from
the chronological input. See `installed`, `exact`, `initialized`
and `nonregular`.

Write N for the length of the bit tape and m for the number of
U frames before the middle D, less one. The frame at the very
start sets b, which is its bit 10. The new strobe count is

```
base(N) + middle(N,m) + lead(N,b).
```

The right count n is used by the western arm. The timing circuit
never uses n except through the common length N. The three terms
require no source simulation, enumeration of generated symbols
or comparison of the operands. The contact time remains prescribed
by the installer. The moving reader contributes no runtime control.

## Derivation

A raw Queue symbol occupies three binary places. Repeating the
same weight c over k chunks of p places gives the geometric sum

```
S(p,c,k) = c × (2^(pk) − 1) / (2^p − 1).
```

Each input frame occupies 42 places, and its single written
token occupies 21. Changing one U to D lowers the raw weight by
4,194,288 before shifting, and raises the generated weight by 14.
With a = 3(N + 3), the entire middle contribution is

```
14 × 2^(a + 12 + 21(m+1)) + 4194288 × 2^(42(m+2)).
```

The leading E contributes 2^(a+1) − 2,147,483,632. The leading D
contributes 1,198,388 × 2^(a + 12 + 21(N/14−1)), accounting for
one further D written while approaching the tap. The remaining
length term uses two geometric sums. The equalities `initial`,
`future` and `age` prove these replacements.

The placement uses the fixed origin to find the tap offset.
With positive delay it passes an all-zero upper continuation
to the inverse solver. This solver still needs earlier boundary
cells from the moving orbit. It never consults the selected cell
at the scheduled tick. `prepped` and `Layout.sameCode` establish
exact equivalence, down to the finite patches.

## Why the two ages differ

`Focus.Path.distinctAges` applies to any cyclic tag table with
the raw Queue launch convention used here. At a common source
step i past the original tapes, two live paths with the same
elapsed strobe count must have started with identical words.
Both destination launches are multiples of 2^(3i), while both
initial packed words are strictly below that number. Equality
of the delays forces equality of the initial words.
`SparseTag.Duel.different` specializes this to the two branches.
The entire contact rows still differ at exactly one site.

The theorem concerns this launch convention. A different
physical mechanism could arrange contact without knowing the
exact launch age in advance.

```sh
python -m unittest discover -s tests -p 'test_forward_loom_weights.py'
```

The checks compare the sum with the direct launch formula over
both branches and unequal as well as equal operands. They also
test the separation of the three contributions at common length.
