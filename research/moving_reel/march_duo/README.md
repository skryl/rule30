# Two generated operands survive a storage round trip

Each round of the [two-place queue](../march_fifo/README.md)
can now put both next operands into storage behind 26 identical
cells, wait any prescribed number of cycles and retrieve both.
The next gate reads the returned data on the same Rule 30 orbit.

```text
        read a,b                  store b,f(a,b)
[a,b] ───────────→ [b,f(a,b)] ───────────────────→ [26 common cells | payload]
     ↑                                                        │
     └────────── restore the 24-cell queue ←──── read both ─────┘
```

For example, repeating XOR from 01 gives 01 → 11 → 10 → 01.
With two waits per round, the queue returns to 01 at tick 1,588
and site −737. These dates describe what to observe. No input or
write from outside the automaton is required after startup.

## One round

The inputs start at sites 12 and 11. Two KEEP passes establish
the first queue at tick 52 and site −26. Let x be the current
western edge of the queue. Let c = f(a,b) and let d be the wait
count for this instruction.

| Elapsed ticks | Site | Contents |
| --- | --- | --- |
| 26 | x−1 | a |
| 52 | x−14 | b |
| 130 | x−65 | Queue holding b,c |
| 312 | x−156 | Stored b,c |
| 312+52i, 0 ≤ i ≤ d | x−156−26i | Stored b,c |
| 330+52d | x−146−26d | 22-cell reply |
| 408+52d | x−185−26d | Queue holding b,c ready for the next gate |

A [write](../../../Rule30/MovingReelMarchDuo.lean) uses the March command
`(14e3530,163a,81808e)` followed by six KEEP passes. Another KEEP
complements both bits in storage. A second KEEP restores them.
For stored pair u,v the western 26 cells always read `0x2dd284a`.
Offset 28 gives v and offset 35 gives u AND v. Offset 35 OR the
complement of offset 39 gives u.

| u,v | 41-cell stored word | 22-cell reply | Restored 24-cell queue |
| --- | --- | --- | --- |
| 00 | 1b24edd284a | 3876e8 | 4f98f7 |
| 01 | 1d6b2dd284a | 3130e8 | af98f7 |
| 10 | 1524edd284a | 0076e8 | f7d8f7 |
| 11 | 0ceb2dd284a | 0130e8 | 1598f7 |

All words use hexadecimal with the low bit westernmost. A common
[18-tick rightward read](../../../Rule30/MovingReelMarchDuoScan.lean)
produces the reply. Three KEEP passes restore the queue.
The [round theorem](../../../Rule30/MovingReelMarchDuoRound.lean) preserves
the entire following western field and works with arbitrary cells
east of the input word. In particular no special eastern filler
is required to protect either operand.

## Initial conditions and scope

The [one-orbit theorem](../../../Rule30/MovingReelMarchDuoProgram.lean)
identifies the physical sites read in every round and proves the
recurrence directly between those sites. Both returned operands
feed the next Boolean computation. Only the gate and delay schedule
determine the western field. The [infinite installer](../../../Rule30/MovingReelMarchDuoLine.lean)
uses the same field for all four initial inputs. Every eventually
periodic schedule admits an [eventually periodic west](../../../Rule30/MovingReelMarchDuoExterior.lean),
whose period can depend on the schedule.

Every [finite program](../../../Rule30/MovingReelMarchDuoFinite.lean)
uses the same period-143 west and blank east. For total time T
and westward displacement D including startup, the finite patch
fits between sites −D−32T and 23. The terminal phase is
252+39T−D. The installer uses the instructions up to the selected
length, with no need to predict the generated bits.

The storage width remains two logical bits. This is a repeatable
read and rewrite with a programmable delay. The duration and gate
sequence are chosen in advance. Unbounded storage and steering
future instructions by computed values remain open.

## Independent replay

```sh
python3 -m research moving_reel_march_duo 6 01 --turns 3 --delays 2
python3 -m research moving_reel_march_duo 60f9 10 --delays 0 2 19 1
python3 -m research moving_reel_march_duo 6 10 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_march_duo.py'
```

The [replay](moving_reel_march_duo.py) checks the raw commands,
data words, individual operand sites and all storage waits.
By default it materializes the causal cone. The `--full` option
materializes the entire finite patch with the fixed exteriors.
The `--turns` option selects a finite observation of a periodic
program. [Tests](../../../tests/python/moving_reel/test_moving_reel_march_duo.py) exercise
all 64 gate and operand combinations.
