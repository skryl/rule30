# Lane at the fixed detector

[Lane](../lane/README.md) prepares one trial for the two inputs
`10` and `00`. The cyclic table is (1, empty). A deletion of a one in the
second phase is marked. The positive run writes a one, passes a zero,
writes from the generated one and reaches the mark on its child.

[This replay](watch_head_canal_lane_full.py) builds the complete finite
patch at minimum period. It uses the two boundary columns of the original
carrier for a common inverse strip. The only input change is site 2680566.
The moving reader's initial head lies at site 2552963. Changing that
head is a separate intervention, with a different effect on the orbit.

```sh
make preload_fast orbit_fast
python -m research watch_head_canal_lane_full 10 --scan
python -m research watch_head_canal_lane_full 00 --scan
python -m research watch_head_canal_lane_full 10 --edit head --scan
python -m research watch_head_canal_lane_full 10 --edit birth --scan
python -m research watch_head_canal_lane_full 10 --edit parent --scan
```

The runner selects AVX-512, AVX2 or scalar at runtime. Drop `--scan` for
a short check of the local contacts on the complete installation. Pass
`--extra 1` to translate the finite patch 41 sites east and add a
129-tick relay. The alarm still reads **sites 0 and 1**, starting at tick
zero. Its only condition is the word `01`. The scan horizon equals the
predicted first arrival. A missing report through that tick is a
finite observation. All-time conclusions require a separate proof.

## Individual checks

The four samples are at the **positive** command coordinates on all rows.
They are taken before each optional diagnostic edit. These samples on
`00` are spatial comparisons. Its passive reader stops at the empty queue
on tick 486. The field is taken after any edit at tick 63810.
The station column gives the site immediately west of the local word.

| Input | Flip on copy | Samples | Field | Station | Tick | Local word |
| --- | --- | --- | --- | ---: | ---: | --- |
| 10 | none | 1011 | 0xa23800 | 2616743 | 63834 | packet 0xadb |
| 00 | none | 1010 | 0xa3e800 | 2616743 | 63823 | lock 0x75c |
| 10 | head | 1000 | 0x4e82f5 | 2539704 | 63816 | lock 0x45c |
| 10 | birth | 1000 | 0xa9c2bd | 2548191 | 63815 | lock 0x55c |
| 10 | parent | 1010 | 0xab09ee | 2548642 | 63813 | lock 0x55c |
| 10 | late | 1010 | 0xa8c800 | 2616743 | 63823 | lock 0x25c |
| 10 | child | 1011 | 0xa22800 | 2616743 | 63823 | lock 0x25c |

The packet occupies 16 bits and each lock 11 bits. Read the low bit
at the left. The local positive check follows the first three hops.
All 63823 hops to the fixed receiver are covered by the Lane theorem.

For an independent audit, the 2680566 ASCII digits in order of increasing
site have these SHA-256 digests, with no newline.

```text
10  6ffd2691944ccfadeeead009e7a799a16448639343376789d69b30f1154255f8
00  0389f55db2b7a87f580dd0c4f094a8e73b6431bed8db6d0a3e1ddbc6f77a6458
```

The full AVX-512 runs at zero extra stations gave a first match at
8297001 on `10` and no match through 8297001 on `00`. The
[physical result](../../../Rule30/WatchHeadCanalLaneResult.lean) proves
silence for all future ticks on `00`. Each scan uses the ordinary
cone of the two detector cells and examines 8297002 rows.

The same full scans found no match on the three separate early copies.
The [early intervention proof](../lane_early/README.md) covers
every future tick. It locates each lock at tick 63810 in its actual
phase. The table above follows that station a few ticks longer to
give the phase-zero word used by the replay.
