# A countdown that clocks a second unbounded operand

Two nonnegative integers enter as disjoint finite patches on a blank Rule 30
row. At each visit the eastern count decreases by one while the western count
increases by one. When the eastern count reaches zero, an ordinary cell goes
high and the incoming pattern changes. The entire western value remains
recoverable. For one choice of seed the changing pattern also makes the
fourth binary digit visible, combines it with a borrow from the three lower
digits and produces complemented parity.

Run from the repository root with

```sh
python -m research.general.grid_revisit.grid_revisit_visit --east 6 --west 17 --precision 8
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit.py
```

The replay uses the packed `orbit_fast` runner when available. It samples
one uninterrupted forward orbit. The tests additionally run a separate
single-cell intervention to verify causality.

## Where to look

Number rays by `r = t − site`. Thus the cell at ray `n+8` on tick `t`
has physical site `t−n−8`. Eastern count `i` sets `n = 308 + 20i`. From
east to west the initial nonblank region consists of the following pieces.

| Rays | Content |
|---|---|
| 0 through 15 | Fixed eastern header |
| 16 through 15 + 20i | i countdown records |
| 16 + 20i through n − 1 | Fixed 292-cell receiver |
| n through n + 5 + 24a | Western encoding of the independent count a |

The ray immediately outside each end and all further rays start blank.
Changing the western operand leaves every header, record and receiver cell
alone. The 204-tick approach advances the western encoding by 17. At visit
`j`, for all `0 ≤ j ≤ i`, the physical state is

| Tick | Eastern count | Western count |
|---|---|---|
| 0 | i | a |
| 204 + 12j | i − j | a + 17 + j |
| 216 + 12i | exit trace | a + 17 + i, using the exit decoder |

On every visit the raw bit six ticks later at ray `n+1` is one exactly
when `j = i`. For the example above the western visits run from 34 to 40.
The last visit is at tick 276 and the zero contact at tick 282.

## How the clock stores a number

In the moving coordinates, a cell becomes itself XOR the OR of the two
rays immediately to its east. Encode the effective incoming pair by a trit.
If the nearer bit is set, use 2. Otherwise use the farther bit. For an
integer x holding a western strip in increasing ray order, starting at its
least significant bit, trit p advances that strip by

```python
x ^= (x << 1) | (x << 2) | ((1 << p) - 1)
```

One clock pulse Q is the chronological word `200212201220`. The seed is
the six-bit word with integer value `32 + 2 + 4q + 16(b XOR [q=3])`,
where q ranges from 0 to 3 and b is one bit. Encoding a means applying Q
a times. The high edge advances exactly 24 rays per pulse, so the count
has no fixed capacity. On the final positive visit, `200212200020` acts
identically on this whole western strip. At zero the word changes to
`2012221212121212020`.

Every update of a finite prefix is invertible, as a bit only XORs with a
function of earlier rays. If two strips first differ at one ray, a common
incoming trace preserves that first difference. To read binary digit k,
take the first ray changed by adding `2^k` to the zero encoding. Compare
that ray with its predicted value given the already recovered lower digits.
This also works after a known common exit trace. For `q=2, b=0`, the first
eight offsets are 2, 3, 5, 8, 9, 11, 16 and 17. The replay's precision
argument only sets how many digits the external decoder recovers.

## Direct physical arithmetic

Choose `q=2, b=0`. Write `A = a + 17 + i` and `T = 204 + 12i`.
The following are single cells on the same ray `n+8`.

| Tick | Raw bit |
|---|---|
| T + 8 | Bit 3 of A, numbering from zero |
| T + 9 | Complement of bit 3 of A − 1 modulo 16 |
| T + 14 | Complement of the parity of the low four bits of A |

At T + 8 the two neighbouring rays `n+6, n+7` are both zero exactly when
the low three digits of A vanish. The next Rule 30 update therefore gates
the visible fourth digit with the complement of the borrow. Replacing
only that digit after reading it reverses the T + 9 output. This result
concerns one digit. It does not assert a simultaneous decrement of the
entire western value.

The visit timing, zero contact and digit operations all occur within Rule
30. Recovering an arbitrary requested number of binary digits uses an
external decoder. A reusable conditional update of the full western
operand and an intrinsic all-time halt signal remain open here.

## Lean results

- [Count](../../../Rule30/GridRevisitVisitCount.lean) proves the whole-strip
  update and the two-count invariant at each visit.
- [Clock](../../../Rule30/GridRevisitVisitClock.lean) proves the finite
  high edge and the unbounded clock construction.
- [Read](../../../Rule30/GridRevisitVisitRead.lean) proves recovery before
  and after a common incoming trace.
- [Input](../../../Rule30/GridRevisitVisitInput.lean) places both finite
  operands and relates the decoded values to physical Rule 30 rows.
- [Nibble](../../../Rule30/GridRevisitVisitNibble.lean) proves the raw digit,
  borrow, intervention and parity claims.
- [NibblePhysical](../../../Rule30/GridRevisitVisitNibblePhysical.lean) locates
  these cells and the one-site trial on the loaded orbit.
