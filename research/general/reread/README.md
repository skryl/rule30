# Parallel receivers for archived writes

Every completed low write on the [growing tape](../append/README.md)
controls a separate physical gate **1,411 ticks after each
checkpoint**. The gate output is used again 416 ticks later. This
holds simultaneously for all programmed and newly allocated records,
including records arbitrarily far behind the newest pair.

[Ordinary and comparison runs](../../../Rule30/RecurrentRereadTrace.lean) ·
[Receiver triples](../../../Rule30/RecurrentRereadGates.lean) ·
[Gate response](../../../Rule30/RecurrentReread.lean) ·
[Retention](../../../Rule30/RecurrentRereadBoard.lean) ·
[Replay](recurrent_reread.py)

## Reading the gates

Use the schedule, m, E and t from [the tape](../append/README.md). Start
at checkpoint n, tick 416 + t. For each i ≤ n, call its stored low
bit L and use the following ray offsets. The table’s three inputs
are in physical left-to-right order.

| Record | Low ray | First receiver ray | Triple |
| --- | ---: | ---: | --- |
| i < m | −9 | −2076 | 1, 0, NOT L |
| i = m + 2j | −1591 | −3652 | 1, NOT L, 0 |
| i = m + 2j + 1 | −404 | −2466 | NOT L, 1, 1 |

At delay d from the checkpoint, ray y here names physical site

    −192 + t + d − 19 E(i) + y.

Read the triple on the first receiver ray and its next two
neighbors at d = 1,410. At d = 1,411 the center gate has written L
on the first receiver ray. At d = 1,827 the second receiver 608
rays farther left also shows L. The latter displacement is 192
sites to the left in stationary coordinates.

## Independent physical comparisons

The theorem `Reread.batch` permits two arbitrary masks e and f,
each selecting any subset of the first n+1 records.

1. At checkpoint n invert only the low cells selected by e.
2. Run through any number r of further checkpoints without another
   change. At checkpoint n+r each of the n+1 old lows still shows
   its new value, L XOR e(i).
3. Each first receiver now reads L XOR e(i). Its actual previous
   triple is given by the same table with this updated bit.
4. Optionally invert only the first receiver outputs selected by f.
   At the second receivers the results are L XOR e(i) XOR f(i).

Thus each bit can be tested independently even after arbitrary
further allocation times. There is no need to resupply a storage
change for a later read. With both masks empty all results refer to
the unedited evolution from the fixed seed.

The first and second receiver gates of different records have
disjoint relevant neighborhoods. The proof checks the 102-cell
packet immediately before each second receiver, including after an
isolated change to the preceding gate. Each neighborhood is restored
by the long checkpoint schedule. Edits are comparisons to test which
physical sites control these responses.

## A short example

```sh
python3 -m research recurrent_reread 101
python3 -m research recurrent_reread 101 --storage
python3 -m research recurrent_reread 101 --storage --gate
python3 -m research recurrent_reread --fresh 1
```

The first three runs follow one programmed pair with NAND inputs 11.

| Tick | Site | Ordinary | Storage change | Both changes |
| ---: | ---: | ---: | ---: | ---: |
| 475 | −142 | 0 | 1 | 1 |
| 1,886 | −798 | 0 | 1 | 0 |
| 2,302 | −990 | 0 | 1 | 0 |

The replay directly evolves finite cones. It reaches the last
programmed pair or a specified fresh pair on the short schedule.
It does not attempt the long recurrence intervals. The Lean proof
establishes the simultaneous result for every checkpoint.

## Limits

The receivers are at predetermined relative locations. Each reads
one low bit. The proof gives no head that can select an earlier
record and combine its bit with another independently stored value.
A receiver can be triggered indefinitely without the stored bits
providing general memory access to the allocating mechanism.
