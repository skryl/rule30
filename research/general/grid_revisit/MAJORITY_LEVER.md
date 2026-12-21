# A live high digit controls a fresh cell

The [short arithmetic panels](MAJORITY_HIGHER.md) combine consecutive
digits of a count. A different 13-ray panel reaches an arbitrarily high
digit and uses it to enable or block a write from a generated bit.
The output is on a moving ray at a count-dependent time.

## Input and timing

Fix `k ≥ 0` and a list of nonnegative weights `w`. The input sites contain

* A flag `b` at the first weighted pin.
* One literal per weight. These give a weighted sum `a`.
* A separate literal `v` at the western end of the finite patch.

The pulse source uses weights `1 :: map (4 * 2^k * ·) w`, so it generates
`4 * 2^k * a + b` pulses. The [digit converter](../../bobbin/relay/TWENTY_THREE_CRYSTAL_DIGIT.md)
keeps `b` as the final marker and produces `i = 2^k * a` 48-tick groups.
Thus bit `k` of the quotient is `h = a % 2`. The spacing is part of the
encoding. This does not extract bit `k` while admitting arbitrary lower
digits of `i`. The pulse source is linear in the scaled weights, hence
exponential in `k` for a fixed nonzero list.

In ray coordinates the 13-bit word is `0x13f3`, low bit first. Let `n` be
the beginning of this word. At tick `48i+104` after the converter hands
off to the word, the two rays `n+11,n+12` hold `(0, NOT b)`. The entire
stock to their west is exactly a 48-tick memory after `i` periods, regardless
of `b`. Its chronological trit clock is

```
212000121202012200021220121212122000021222020122
```

The first changed ray `j(k)` after `2^k` periods from blank stock satisfies
`k ≤ j < 96 * 2^k`. Its first values are `0,2,3,6,8,9,11,13,15`. All
preceding memory rays are zero at contact. Ray `n+13+j` is `h`. The next
ray is the live data bit `d = v XOR polarity XOR correction(k,a % 4)`.
The polarity is one fixed preparation bit of the input-independent header.
The correction is the bit at `j+1` of that clock on blank stock after
`2^k * (a % 4)` periods.

## The physical write

Write `A = NOT b` and `f = floor((j+1)/2) % 2`.
The generated bit travels through the intervening zeros at two rays
per tick. Here the delays are from contact. At absolute tick `t`,
ray `r` means ordinary Rule 30 site `t-r`.

| Ray | Delay | Raw bit |
| --- | ---: | --- |
| `n+13+j` | `1 + floor(j/2)` | `h XOR A` |
| `n+14+j` | `1 + floor((j+1)/2)` | `d XOR (f AND h) XOR (h OR A)` |

Flipping only the generated marker at contact changes the second write
exactly when `h = 0`. Flipping only the high digit changes it exactly
when `A = f`. These diagnostic edits test causation. The ordinary run
needs no edits, clock observer or external control to perform the write.
Reading the result still requires its timing and position. This is not
an intrinsic halt criterion or a universality proof.

## Verification

The Lean modules `GridRevisitMajorityHigherLever`, `HigherCross`,
`HigherOperand`, `HigherWrite`, `HigherSource` and `HigherRule` prove
the memory handoff, propagation across an arbitrary zero interval,
the two writes and the finite physical board. The key theorems are
`Rule30.Grid.Revisit.Majority.Higher.Lever.original`, `assigned` and
`branch`. Theorems `literal`, `single`, `last` and `operand` check the
individual input sites.

```sh
python -m research.general.grid_revisit.grid_revisit_majority_lever 2
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_lever.py'
```
