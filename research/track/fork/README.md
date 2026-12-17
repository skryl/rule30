# A physical variable-length append and independent readback

One ordinary finite Rule 30 row runs the leading halving rounds,
the first variable-length substitution and the next read of the
eight-rule source. The program payload P is either `1` or `11`.
For any word w of length `2^d m` with m odd, the exact raw tapes
agree at all generation boundaries 0 through `2d+4` inclusive.
The same layout size, sampling positions and times work for either
program and every input of that length.

This extends the [halving array](../brake/README.md). It demonstrates
an append inside a reserved slot and the causal reuse of the extra
generated bit. Each generation is evaluated in parallel. The proof
ends before another sweep could require parity information from
earlier variable-length outputs. There is no general serial queue,
unbounded reuse beyond that point or fixed halt alarm.

## A ten-letter example

From the repository root, use the project Lean and Python environments.

    lake build Rule30.TrackForkFlow
    python -m unittest tests.python.track.test_track_fork
    python -m research.track.fork.track_fork_masks
    python -m research.track.fork.track_fork 0000100000 1 --probe 1 --backend python
    python -m research.track.fork.track_fork 0000100000 1 --payload 1 --backend python

The patch has 139,920 sites, with zero tails. Input index 4 is a
one. This is the second surviving letter when the source switches
to phase four. Program `11` produces two ones there. Program `1`
produces one. The extra eight source commands are real, although
they occupy the same amount of physical time in this parallel array.

| Rule 30 tick | Source pops for P=11 | Cursor | Raw tape length for P=11 | Length for P=1 |
|---:|---:|---:|---:|---:|
| 51 | 0 | 0 | 80 | 80 |
| 135 | 80 | 0 | 120 | 120 |
| 219 | 200 | 0 | 40 | 40 |
| 303 | 240 | 0 | 60 | 60 |
| 387 | 300 | 4 | 24 | 24 |
| 407 | 324 | 4 | 44 | 36 |
| 427 | 368 | 0 | 16 | 8 |

The last tapes are `0100000001000000` and `01000000`.
The second program has completed 360 source pops by tick 427.

## What is in the cells

For `C(k)=51+84 k`, set `T=C(2d+2)`. Each of the twelve lanes per
letter has width `B=2 C(2d+4)+56`. In slot i the origin of lane r
is `z=B(12i+r+1)-40`. Changing a single input letter flips only
the two origin bits in lanes 2 and 3. Nothing in the western
preparation depends on the value of any input letter.

Relative site j at tick t means physical cell `z+j−t`. The first
boundaries occur at C(k) for k from 0 through 2d+2. Measure again
at T+20 and T+40. Each boundary uses five raw bits per lane in the
following order.

| Offset | Meaning |
|---:|---|
| 3 | Recurring carrier |
| 31 | First X bank |
| 39 | First Y bank |
| 11 | Additional Y bank |
| 32 | Additional X bank |

The two X banks use lanes 2–9. The Y banks use lanes 0–7 with
one four-bit spacer taken from lanes 8–11 of the first Y bank.
The projection keeps all nonzero letter records in physical order
and drops only all-zero banks. The same comparison applies at
every boundary without knowing the current phase, retained indices
or tape length. None of these observations drive the evolution.

Slots erased before T use the original western impulse. The remaining
slots are `i=2^(d+1) j`. At T they receive an 80-bit western strip,
with low bit at relative position −80. The high end of the strip
abuts the recurring 40-bit data prefix. The strip is indexed by two
structural decisions. The first is enabled only in lane 3 for program
`11`. The second is true for odd j. No source simulation is needed
to prepare these four constants.

| Enabled | Retained | Western strip |
|---|---|---|
| No | No | `0x306cccc4e8` |
| No | Yes | `0` |
| Yes | No | `0x27d1b6809b57e1f9` |
| Yes | Yes | `0x27d1b6ba8e746ff5` |

`track_fork_masks.py` reconstructs the strips by solving the western
Rule 30 recurrence from two short lists of site-pair values. The
values describe target behavior during synthesis. Only the initial
patch is supplied at runtime. The Lean proof evolves the resulting
strips and data through every transition. It also verifies that
switching programs leaves the positive 40-bit prefix at T unchanged.

## Checking the data dependency

On any retained one with P=`11`, the unedited five-bit readings on
lane 3 are `11000 → 10110 → 11001`. At T the single generated high
at offset 3 feeds both highs at offsets 3 and 11 in the middle row.
Resetting only the earlier carrier suppresses both of them. Starting
from the ordinary middle row, change only these two cells and evolve
20 more ticks. The kernel verifies all four outcomes.

| Pair at offsets 3 and 11 | Five bits at T+40 | X pair at offsets 31 and 32 |
|---|---|---|
| 00 | 00000 | 00 |
| 01 | 00001 | 01 |
| 10 | 11000 | 10 |
| 11 | 11001 | 11 |

The last row is the unedited orbit. The other rows are separate
causal tests. In particular, removing just the extra generated bit
leaves the first X high intact. The preloaded strip cannot determine
the two outgoing X bits independently of the actual intermediate
state.

## Checked statements

The namespace is `Rule30.TrackFork`. The root `TrackForkFlow`
imports the whole result.

- `layout`, `finite`, `inlet` and `at_switch` establish the physical embedding.
- `tables`, `common`, `Covers.final` and `choice` handle the four western strips.
- `earlier_reuse`, `grows`, `intervene` and `reuse` establish the causal tests.
- `rule_five` identifies the variable-length high source command.
- `generations` compares the assembled raw records to the literal eight-rule source for every stated boundary.
