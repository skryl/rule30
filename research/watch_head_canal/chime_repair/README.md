# Recovering the missing bit of the 0110 write

The [original Chime experiment](../chime/README.md) runs
unchanged. Its first instruction appends 0110. At tick 170 the four
data sites 201, 200, 198 and 195 carry that word. Site 0 misses
its first high at 1169.

Does the same word work if the write went wrong? Take a copy of
the same initial row. At tick 138 invert site 171 on the ray
carrying the initial head. Evolve normally for another 32 ticks.
Fifteen sites now differ from the original at tick 170.

```
167 169 171 175 179 180 182 184 186 188 189 193 194 198 203
```

Only one of the four output bits changed. The third, at site 198,
fell to zero. Compare all sixteen assignments at the same four
sites in this interrupted run.

| At tick 170 | Earlier change | First missing high at site 0 |
| --- | --- | --- |
| 0110, original write | None | 1169 |
| 0100, damaged write left alone | 171 at 138 | Never |
| 0110, repair only site 198 | 171 at 138 | 1195 |
| Any other word besides 0110 | 171 at 138 | Never |

Restoring a single bit recovers the signal two full heartbeats
later. All fourteen other differences remain. The four cells at
−3 through 0 show 0011 at tick 1182 and 0010 at 1195. The input
at sites 1 through 16 just before this last tick is 0x1adb, low
bit first. It differs from the original regenerative packet 0xadb.
No claim about repeating this repaired packet over a long chain
is needed.

**Scope.** These are diagnostic edits to copies. Only the first
row of the table is the original uninterrupted computation. The
same four-way test on each bit works on two distinct histories,
but [altering a rule bit](https://rule30.computer/#circuits?demo=growth&mode=qflag&word=RULE&t=170)
can still produce 0110 and permanent quiet. There is no general
recognizer for a freely placed word here.

[Repair](../../../Rule30/WatchHeadCanalChimeRepair.lean) proves the intermediate
fields and checks that every other assignment has reached a closed
quiet set by 806. [Restored](../../../Rule30/WatchHeadCanalChimeRestored.lean)
proves the first loss, both all-time equivalences, and the exact
mask of differences after repair. The replay uses the native
vectorized runner when built.

```sh
lake build Rule30.WatchHeadCanalChimeRestored
python -m unittest discover -s tests -p test_watch_head_canal_chime_repair.py -v
```
