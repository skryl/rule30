# The last generated singleton at a stationary receiver

There are two equal-length inputs at each depth. Their Rule 30 rows
differ at one cell. One input runs forever. On the other, the first
consecutive pair of zeros at site 2 ends exactly at the clock of the
first empty queue. The head of the final singleton travels through
sites 12, 11 and 10 on consecutive ticks.

On the continuing input, the last bit of a newly emitted pair can be
changed while two symbols still precede it. The modified queue reads
`100`, `00`, `0` at the same stationary port and causes the first
missing high at site 2. Changing the arrived singleton back four ticks
after the original edit keeps the receiver quiet forever.

**Scope.** The two input families have a known length-dependent trial
date. The installation copies one operand and exploits the structure
of those families. Early measurements cover phase-zero heads. The
literal six-phase readings late in the continuing run also occur on
the periodic background. The intervention establishes a causal path
for one emitted suffix. It does not establish general queue storage,
the ability to resume arbitrary writing after rescue, or universality.

## Source

Use the six appendants `(10, 11, ε, 01, ε, 0)`. A command deletes
one symbol and appends its word only for a 1. The input consists of
`L` copies of `10`, one `11`, and `N−L−1` more copies of `10`.

| Depth | Pair count N | L continuing | L terminating | Six-command rounds K | First loss if terminating |
|---|---:|---:|---:|---:|---:|
| 0 | 11 | 3 | 9 | 7 | 4043 |
| 1 | 30 | 6 | 24 | 17 | 9763 |
| 2 | 87 | 15 | 69 | 46 | 26351 |

The recurrences are `N' = 3(N−1)`, `L' = 3(L−1)`,
`K' = K+N−1`. A full generation rewrites ordinary blocks
`101010 → 10` and the exceptional block `111010 → 1011`.
Consequently one complete pass over the depth-`d+1` word gives
the depth-`d` word. Exactly `6K` commands leave a single generated
symbol `b`. All previous phase-zero heads were 1.

* When `b=0`, command count `6K+1` is the first empty state.
* When `b=1`, the cycle is `1 → 10 → 011 → 11 → 101 → 01 → 1`.
  The step from `11` to `101` consumes the first 1 and appends `01`.

## Timing and physical row

The encoder takes the original bit at zero-based index
`2 L(continuing)+1`. It constructs the Cut input
`001 b01 (101)^(K−3) 1`. The ordinary Cut board supplies the
period-143 western background, a patch of length `1435+3212(K−1)`
at site 9 and an all-zero eastern tail. The independent cell is at
`22+286K`. Neither the observer nor the installer simulates the CTS.

State `6k+r` corresponds to tick `572k+offset[r]`, with offsets
`24, 39, 584, 590, 592, 595`. The observer scans site 2 **every tick**.
The first disagreement with the bit eleven ticks earlier is a missing
high. Equivalently detect the first `00`, dating it by its second zero.
The continuing run keeps its original eleven-tick signal indefinitely.

For any continuing round `k ≥ K`, set `T=24+572(k+1)`. Read as many
sites as the queue length, starting at site 10. The table gives the
observable contents at depth zero with `k=7`.

| Command count | Tick | Continuing | Flip at T−4, site 12 | Also flip at T, site 10 |
|---|---:|---|---|---|
| 45 | 4594 | 11 | 11 | 11 |
| 46 | 4596 | 101 | 100 | 100 |
| 47 | 4599 | 01 | 00 | 00 |
| 48 | 4600 | 1 | 0 | 1 |
| 49 | 4615 | quiet | first loss | quiet forever |

The values at an intervention tick include that change. These are
separate experimental copies. No such interventions are required on
the natural terminating and continuing rows. At `K=7` a different,
earlier physical control at tick 4024, site 12 reproduces the natural
terminating column through tick 4043. The emitted-pair interpretation
starts at 4596.

The receiver is protected after the rescue, but the next phase-zero
read at tick 5172 gives 0 where the original continuing row gives 1.
A change at site 11 at tick 4599 in place of the site-10 rescue can
delay the missing high to 4626. The replay tests check these two
limits directly on finite light cones.

## Verification

```sh
lake build Rule30.CompassQueueFlareFinalBitRescue
python -m unittest discover -s tests -p test_compass_queue_flare_final_bit.py
python -m research compass_queue_flare_final_bit 0 --stop
python -m research compass_queue_flare_final_bit 0
python -m research compass_queue_flare_final_bit 0 --damage 7
python -m research compass_queue_flare_final_bit 0 --damage 7 --rescue
```

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit`.

| Module suffix | Main results |
|---|---|
| `Source` and the base module | `rewrite`, `reach`, `generated`, `every`, `exhaust`, `rescue` |
| `Code` | `copied`, `one`, `common`, `budget` |
| `Clock` | `heads`, `singleton`, `byStep`, `timed`, `correct` |
| `Loop` | `background`, `everyCommand`, `output` |
| `Edit` | `only`, `emitted`, `firstPair`, `pending` |
| `Rescue` | `path`, `compensated`, `veto`, `causal`, `matched` |
