# One stationary return per cyclic tag step

One Rule 30 program executes the appendants `ε, ε, 011` on ten initial tapes. Each source step takes 13,263 ticks. The same physical sites display each tape bit and occupancy flag at every step, independently of the cursor. A fixed vertical word at site −749 appears exactly when the queue is empty.

This machine has ten possible tapes, with at most five live bits. The ten tapes do not provide five independently writable bits. The result proves a bounded cyclic tag computation with a physical alarm. An unbounded queue and a universal source simulation remain open.

## A write followed by a reread

Each step consumes the head bit. If the head is one, it appends the current word. The cursor advances through three appendants, then repeats. Empty stays empty. Starting from `011` gives

```text
011 → 11 → 1 → 011 → 11 → 1 → 011 → …
```

At the third step the entire old tape is consumed. Its final one triggers a fresh `011`. Every subsequent group of three steps reads those bits in order, including the one that triggers the next write. The [reread theorem](../../../Rule30/HiddenTileHollySixteenTenTagCycle.lean) verifies this on a single unedited Rule 30 orbit for every round.

Starting from `1011` gives `1011 → 011 → 11 → 1011`. Here the fresh `011` joins one surviving bit. Starting from `01011` gives `01011 → 1011 → 011 → 11 → 1 → ε`. The third step encounters a zero, so that visit appends nothing.

## The same clock for every tape

| Initial tape | First empty step | First missing high at −749 |
| --- | ---: | ---: |
| ε | 0 | 1,343 |
| 0, 1 | 1 | 14,606 |
| 01, 11 | 2 | 27,869 |
| 01011, 11011 | 5 | 67,658 |
| 111, 011, 1011 | Never | None |

The three nonhalting traces are identical at every tick and repeat after 39,789 ticks. On a halting input the only differences are missing highs, one every 13,263 ticks starting at the indicated time. The [unclocked detector](../../../Rule30/HiddenTileHollySixteenTenTagAlarm.lean) recognizes the same 4,096-tick vertical word as the [countdown](../holly_sixteen_count/README.md). It starts 653 ticks into each empty visit. Lean excludes all other alignments.

The program uses two landing commands on the [ten-state register](../holly_sixteen_ten/README.md). Each period runs [338578](../../../Rule30/HiddenTileHollySixteenTenCut.lean) twice and [120366](../../../Rule30/HiddenTileHollySixteenTenPrint.lean) once. The [refinement proof](../../../Rule30/HiddenTileHollySixteenTenTagRun.lean) checks the source update on every reachable tape at each cursor and proves the physical register returns with its western continuation intact. The full program admits common periodic exteriors. A positive western period exists with bound 39,789 + 2^79,578. Its explicit value is unknown. The eastern exterior can be all zeros.

## Reading the queue directly

A pair below gives a tick offset from the start of the step and the physical site. Data is padded with zeros. The occupancy flag distinguishes padding from a stored zero.

| Queue slot | Data | Occupied |
| --- | --- | --- |
| First | (44, −12) | (1,343, −749) |
| Second | (17, +9) | (14, +3) |
| Third | (22, +12) | (14, +15) |
| Fourth | (30, +2) | (30, +2) |
| Fifth | (29, +5) | (29, +5) |

For these particular tapes the last two slots always contain one when occupied. This explains the two shared taps. [Lean verifies all ten observations](../../../Rule30/HiddenTileHollySixteenTenTagRead.lean) at every step. Only the alarm column is needed to detect emptiness.

## Replay

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_tag --full
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_tag.py
```

The replay constructs the west once for the requested horizon, including an extra turn to cover the last sensor cone. It samples the raw orbit and compares the data bits, length flags and returning four-cell register against an independent queue update. With `--full` it scans every tick of the fixed column for the vertical word.
