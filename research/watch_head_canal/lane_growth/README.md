# Two input taps and two unbounded silent runs

The cyclic table is **(1, 0011011000101, 1, ε, ε, ε, ε)**.
Mark a 1 at phase three, counting from zero. On all four
two-letter inputs, read the same pair **01 at sites 0 and 1
on every ordinary Rule 30 tick**. Only 10 ever fires. Its
first mark reads a second-generation child. On 01 and 11 the
queue grows without bound while the detector stays silent.

| Input | First two command ticks | Second command ends | Source outcome | Fixed detector |
| --- | --- | ---: | --- | --- |
| 00 | 0, 54 | 486 | Empty at step 2 | Silent forever |
| 01 | 0, 54 | 522700654994118 | Unbounded | Silent forever |
| 10 | 0, 6930 | 7362 | First mark at step 3 | First 01 at 8297001 + 129 n |
| 11 | 0, 6930 | 4181605239958434 | Unbounded | Silent forever |

## A common installation

Any nonnegative n adds n western stations. Start the patch at
41 n + 1. It has 2552966 cells. Let q = 2552946 + 41 n.
Take the common inverse strip and the 21-bit sender word
from [Lane](../lane/README.md) at period 18. Follow
these with the unmodified 36-site carrier. For input letters
A, B, modify only these two positions in the sender word.

1. At q + 17 put A.
2. At q + 11 if A = 0, or q + 12 if A = 1, put the complement of B.

Those positions are the actual taps 1 and 4 of this row.
The second address depends on the first letter. At their command
ticks the two moving cells have values A and B respectively.
There is no additional input cell on the carrier. In particular,
10 and 11 differ at the single site q + 12. The raw program
100110110001011 appears in the moving header at tick 17,
beginning at physical site q + 61. The passive observer uses
the fixed appendant lengths and the launch age of the two-letter
input. The detector does not need these.

## What happens on 10

On the four commands the tapes are 10, 01, 1, 1. The original
1 writes a parent. At tick 6930 the original second bit passes
while the parent is already present five cells to its west.
At tick 7362 the parent writes a child. At 63810 that child
is the first marked head and launches the [Canal packet](../overview/README.md).
The packet reaches the two detector cells after 8233191 + 129 n
further ticks.

Each row in the next table specifies a **separate diagnostic**.
Flip exactly the indicated cell once. Each edit changes the
child to zero, removes every marked parse at tick 63810 with
the same reader and suppresses every later alarm.

| Tick | Site | Unedited role |
| ---: | --- | --- |
| 0 | q + 17 | First head, 1 |
| 6930 | q + 12 + 6930 | Second head, 0 |
| 6930 | q + 7 + 6930 | Newly written parent, 1 |
| 7362 | q + 7 + 7362 | Consumed parent, 1 |
| 63810 | q + 63810 | Marked child, 1 |

The two simultaneous contacts at 6930 are independently
necessary for the observed alarm. Flipping the pass on that
row is a different test from starting with 11. The ordinary
four runs have no interventions.

## Repeated misses and the limit of the experiment

Write W = 0011011000101. After 7 + 14 m commands the tape on
01 is 11000101 followed by m copies of 1W. On 11 it is
0110001011 followed by m copies of W1. Fourteen
commands remove fourteen bits and append twenty-eight. The net
gain is one copy. The mark phase is
reached every seven commands and always reads a zero.

The Lean simulation labels every nonempty command at its actual
raw duration. An empty unmarked tape is absorbing and receives
a label every eighteen ticks. The last position where a row
differs from its 36-site translation advances one cell per tick.
It determines the elapsed time. At a fixed time distinct input
rows remain distinct by rightmost propagation. Consequently
each labelled row determines at most one source configuration.

The western receiver still has **one prepared positive time**.
By tick 63810, 00 and 01 have locked at station b − 77039,
and 11 has locked at b − 77531, where b = q + 63810 − 13.
The pass edit locks at b − 68675. Both growing runs thus
lock before the long second write finishes. Their unbounded
commands and repeated phase-three misses are certified on
the moving Queue. The physical receiver never needs to
examine those later misses. Detecting a positive event at
an unknown command index remains open.

## Verification

Import `Rule30.WatchHeadCanalLaneGrowthResult` in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth`.

* `works`, `simulation`, `initial` and `functional` give the correspondence.
* `installed`, `layout`, `address`, `letters` and `firstMove` identify both inputs.
* `births`, `writes`, `together` and `decisions` give the causal checks.
* `repeated`, `expands`, `forever`, `misses`, `runTo` and `unbounded`
  connect the growing tapes to actual raw commands on the row.

The small replay checks the input taps, header and terminal
cones. The full replay reconstructs all 2552966 patch cells.
The optional scan examines every tick through the nominal first
arrival. The Lean lock proof supplies the infinite conclusion.

```sh
make orbit_fast preload_fast
python -m research watch_head_canal_lane_growth 11 --rounds 500
python -m research watch_head_canal_lane_growth 01 --full
python -m research watch_head_canal_lane_growth 10 --veto --scan
```

For comparison, the SHA-256 digests of the full ASCII patches
at n = 0, ordered by increasing site without a newline, are

```text
00 c094c40b318545a1e00a9c33a52a0da08800ad92746a1eda9c116b9301563c64
01 313122f21c0d1068d2e73573772a3841c07446383da67dcbbf7147b340f15435
10 136f629641563e817cb93bac26f182cb651da228573d7118ced6b16fb24ccd30
11 a2645ce992a9b06f16a7d86130ac47dd6ae1afdbdfd83ee8957875e27afd2818
```

In a second AVX-512 replay at n = 0, all four ordinary orbits and
the pass intervention were checked at absolute sites 0 and 1 from
tick 0 through 8297001. Only the ordinary 10 reported, on the last
tick. The 10 and 00 checks reuse the full Lane run and its head edit.
Trimming the periodic suffix past q + 20 leaves both rows identical
to those earlier checks. Infinite silence uses the Lean result.
