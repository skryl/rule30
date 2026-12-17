# A physical write behind a generated pair

[Block.writes](../../../Rule30/PentaTollEastStrikeGridFifoBlockControl.lean)
gives a FIFO write of **any nonempty binary word**. Split the desired
word as `w ++ [b]`. The pair `11` is consumed together. Its replacement
is the full list `w ++ [b]`. Each following command removes one actual
head. The final bit can be chosen in the western schedule or supplied
by a fresh eastern pickup on the same orbit. While the prescribed
heads are removed, site 3 retains the trailing bit. The
[two-live-bit extension](../strike_grid_dual/README.md)
uses this bit to choose the time of another read.

## Exact queue law

Let `B = 524288`. The finite input `p` first follows the
[append rule](../strike_grid_append/README.md). The first high
generates a pair, behind all original unread symbols. At handoff a
nonempty generated queue therefore consists of exactly `11`.

The repeating controller has period `w.length+2` slots. Number its
visits `j` from zero and set `k = p.length + (w.length+2)*j`.

| Slot | Live queue | Action |
| --- | --- | --- |
| `k` | `11` | Sample at site 168, offset 69108. Write `w ++ [b]`. |
| `k+i+1`, `0 ≤ i < w.length` | `drop i w ++ [b]` | Present and remove `w[i]`. |
| `k+w.length+1` | `[b]` | Restore `11` for a one. Drain a zero. |

An empty queue remains empty at every stage. The two gate bits give
the values of `b` for a low and a high pickup respectively. They can
therefore force either value, copy or complement the pickup.

[Block.append, Block.pending, Block.pop and Block.restart](../../../Rule30/PentaTollEastStrikeGridFifoBlockLaw.lean)
prove these list transitions. [Block.runs](../../../Rule30/PentaTollEastStrikeGridFifoBlock.lean)
proves the invariant from one initial Rule 30 row. [Block.difference](../../../Rule30/PentaTollEastStrikeGridFifoBlockControl.lean)
shows that changing the original first head changes only site 7 at
startup. In particular an arbitrary zero suffix and identical program
give both a no-write control and a working writer.

## What is stored physically

[Block.register](../../../Rule30/PentaTollEastStrikeGridFifoBlockControl.lean)
identifies site 7 with the queue head at each boundary. A missing
head defaults to zero. During the prescribed block, sites 7 and 3
store the current head and trailing bit simultaneously. Occupancy
is the OR of site 7 and the complement of site 2. The five eight-site
packets are distinguished as follows.

| Head | Trailing bit | Packet |
| --- | --- | --- |
| empty | absent | 0 |
| 0 | 0 | 3 |
| 0 | 1 | 2 |
| 1 | 0 | 4 |
| 1 | 1 | 1 |

The prescribed block and the original input suffix are supplied by
the western program. The block may be arbitrarily long, but the
eight-cell packet retains only the current head, live trailing bit
and presence. For the trailing singleton site 5 indicates presence
and site 7 is the bit itself. Forcing `b = 1` repeats the block
indefinitely when the original input contains a high.

[Block.strict](../../../Rule30/PentaTollEastStrikeGridFifoBlockControl.lean)
proves that the fixed spatial detector fires exactly at offset
69,537 in empty slots. For a low answer on visit `j`, the first
possible empty boundary is `k + w.length + 2`, after all prescribed
heads and the trailing singleton have left. The stationary 18-tap
test and the predetermined one-cell path with a blank eastern
patch are available at offsets 70,515 and 69,556 respectively.

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_block 1 01 --count 6
python -m research penta_toll_east_strike_grid_block 0 01 --count 4
python -m research penta_toll_east_strike_grid_block 1 01 --gate 11 --count 6
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_block -v
```

The [raw replay](penta_toll_east_strike_grid_block.py) observes
`1, 11, 010, 10, 0, empty` with a live low in the first trial.
Only the last slot reports. The second trial is empty from slot 1.
Forcing the last bit high gives `1, 11, 011, 11, 1, 11` without
an alarm. The [tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_block.py)
also check all twelve command routes on all five packet values.
