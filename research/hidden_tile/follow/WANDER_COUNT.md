# An address computed by one running register

A reader watches sites −1,913 through −1,897 for the first of the
[two marker words](PATH.md). Its first cell is the selected payload.
The circuit decides which payload arrives there using **two indices**.

1. Two independent query masks determine the first row k where
   both are high. If no such row exists, neither word occurs there,
   at any tick.
2. The selected row runs m commands on a register initially set to
   one. Each zero leaves it alone. Each one inverts it. After each
   command that leaves the register low, advance the column by one.
   Thus the column s is the number of odd-parity prefixes.
3. The station reports payload bit s. The next hold instruction
   carries that bit to site −3,154 exactly 3,742 ticks later.

A record contains the m commands and m+1 payload bits. All commands
and payloads are present before the run. No count, parity or selected
index is computed during installation.

## One bit can redirect a whole run

Use the command string `10` and payload `001`. After the first command
the register is low. It remains low after the second. The resulting
column is two. On a comparison run, flip only the register just before
the first command, at site 248,769 on tick 249,444. The same instructions
now leave it high twice, choosing column zero.

| AVX-512 run | First report tick | Column | Result | Later cell |
| --- | ---: | ---: | ---: | ---: |
| Original orbit | 1,010,230 | 2 | 1 | 1 |
| One diagnostic edit | 990,298 | 0 | 0 | 0 |

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_wander_count 1 1 10,001
python -m research.hidden_tile.follow.hidden_tile_follow_wander_count 1 1 10,001 --flip 0
```

The [control theorem](../../../Rule30/HiddenFollowWanderControl.lean)
allows a change after **any** prefix of the selected row. It proves
the register found there and the resulting physical readout. The
earlier prefix count stays in the timing of the wave. The remaining
commands count visits from the new value. The edit is a causal check.
The original orbit performs the lookup autonomously.

## How timing implements the count

Between commands the register traverses 73 copies of a
[two-speed rail](WANDER.md). The rail uses identical initial cells
regardless of the register value. Each low visit adds 73 × 34 = 2,482
ticks of travel time. A two-instruction payload slot consumes 9,966
initial sites in 7,484 ticks. This moves the sample 2,482 sites west.
Exactly one additional slot reaches the detector for each low visit.

After the array the same list of commands runs from zero. Its count
is m − s, making the duration of the whole record independent of s.
Every earlier record therefore contributes the same delay. With
indices numbered from zero, the first marker occurs at

```text
8728 + 490785 m + (991536 m + 99660) k + 9966 s
```

The station does not need this equation to detect or decode its
first word. The replay uses the observed date to report the indices.

## Scope

This construction accepts unbounded finite record sizes and a
common pair of periodic backgrounds. The register repeatedly
controls its own subsequent motion. The records still pass in a
single direction. The first report proves the query masks intersect.
It is independent of the payload value whether a report occurs at
all. The construction leaves autonomous rewriting and revisiting of
the command store open.

* [Timing and register count](../../../Rule30/HiddenFollowWanderCount.lean)
* [Selected record and column](../../../Rule30/HiddenFollowWanderTable.lean)
* [Assembler with fixed background phases](../../../Rule30/HiddenFollowWanderInput.lean)
* [First marker, readout and no-match silence](../../../Rule30/HiddenFollowWanderQuery.lean)
* [Register and arbitrary-prefix diagnostic](../../../Rule30/HiddenFollowWanderControl.lean)
* [Native replay](hidden_tile_follow_wander_count.py)
