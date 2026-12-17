# Three live bits and an unbounded count of KEEP rounds

[MARCH Triple](../../moving_reel/march_triple/README.md) maintains the same three
readable bits every pair of KEEP passes. Its **eastern record keeps
changing forever**. The record carries the age of this computation
even when every visible data port has returned to its old value.

At age `i`, take the row at tick `26(5+2i)` with site `−13(5+2i)` as
origin. For any interval of ages `k,…,k+n`, a *single width* suffices
to distinguish every pair of ages on this orbit. One proven bound is

```
B(p) = 64 × 2^(52p) + 39p + 1
width = B(2n)
```

The bound is very large but independent of `k` and of all initial
contents east of site 49. For the standard installation, the same
width distinguishes all `8(n+1)` combinations of age in the interval
and the three initial bits. The proof allows arbitrary starting ages.
For any desired depth and starting age there are two later ages with
identical records through that depth and a different cell farther east.
The three ordinary ports remain readable throughout.

These statements concern distinguishability of physical records. The
age interval and record comparisons are external. An autonomous reader
which uses that deep difference to select a new operation remains open.

## Why no pair can agree too far

1. A recurring KEEP cut has signature `0x43b09fae2670` on the 52 cells
   immediately to its west, least significant bit first. If the entire
   western field repeated spatially up to the cut with a period of at
   least 64, a translated copy of this signature would lie inside a
   region that returns 13 sites west after 26 ticks.
2. No such copy is possible. Extend the 52 bits eastward one cell at
   a time. Compare the predicted return wherever the available input
   fixes it. At each tick the last known cell being high masks the
   next unknown bit. This lets the check retain one extra cell. Among
   841 surviving prefixes including the root, none extend by 55 bits.
   Lean checks the entire binary search and its soundness.
3. Suppose two snapshots separated by `p>0` passes agree on `B(p)`
   eastern cells. Compare windows of `52p` cells starting every 64
   cells. Two windows coincide by the pigeonhole principle.
4. For each preceding cell the two matching windows determine every
   other input in its `26p`-tick rightmost light cone. The output is
   also known from the hypothesized return. Rule 30 recovers the left
   input uniquely when the other two inputs and output are given.
   Induction extends the coincidence all the way west, contradicting
   the first two steps.

## Replay and verification

For input `010` with blank east, ages 31 and 32 agree on 583 cells
from the moving origin. The next cell changes from one to zero.
This is a finite replay example. The all-age result is in Lean.

| Module | Checked result |
|---|---|
| [ArchiveBarrier](../../../Rule30/CouplerArchiveBarrier.lean) | Western signature and adaptive prefix rule |
| [ArchiveWave](../../../Rule30/CouplerArchiveWave.lean) | Finite search and forbidden spatial repetition |
| [ArchiveAge](../../../Rule30/CouplerArchiveAge.lean) | Uniform observation width at any positive gap |
| [ArchiveResult](../../../Rule30/CouplerArchiveResult.lean) | Three data ports, age separation and arbitrarily deep differences |

```sh
lake build Rule30.CouplerArchiveResult
python3 -m research coupler_archive --waits 32
python3 -m unittest discover -s tests -p 'test_coupler_archive.py'
```
