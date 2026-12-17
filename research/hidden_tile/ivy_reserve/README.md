# An oscillator that survives the first pass through a cyclic table

[Drain.experiment](../../../Rule30/HiddenTileIvyDrain.lean) starts the
[physical queue](../ivy_fifo/README.md) on 11. Use n copies
of instruction 1 followed by ε. The table repeats. Let
P = 194945 and L = P(n+1).

| Turns | Tape | Physical test |
| --- | --- | --- |
| 0 through n | 11 | occupied |
| n+1 through 2n+1 | 1 | occupied |
| 2n+2 onwards | ε | empty |

The first deletion leaves a waiting one, which keeps the queue
alive. Only the second deletion exhausts it. Compare every site-0
sample with the sample L ticks earlier. **The first mismatch is
exactly at 2L + 24483**. This is after an entire pass of successful
comparisons and 8500 ticks after the first empty raw launch.

## A queue with a renewable reserve

[Reserve.experiment](../../../Rule30/HiddenTileIvyDelay.lean) adds a final
instruction 11 to that same table. Its n+2 instructions repeat.
The following inputs share the instruction stream and exteriors.

| Input | Queue behavior | Site 0 |
| --- | --- | --- |
| 1 | Exhausts on the first deletion | First disagreement at P(n+2) + 24483 |
| 11 | The last instruction restores two ones every pass | Period P(n+2) forever |

A separate test flips an occupied writer or its generated child
on the 11 trajectory. Choose **any** copy instruction on **any**
pass. Write k for its turn and a for k modulo n+2, with a < n.
The lost copy leaves one waiting symbol. Exactly n−a subsequent
turns still see a one, through the next deletion. Turn

    q = k + 1 + (n − a)

is the first empty turn. The site-0 [empty word](../ivy_fifo/README.md)
starts exactly at Pj + 24517 for j ≥ q and nowhere else. The
[intermediate tapes](../../../Rule30/HiddenTileIvyWait.lean) and the
[complete report times](../../../Rule30/HiddenTileIvyDelay.lean) both
refer to the same trajectory after that single change. Ordinary
runs have no edits.

## The general comparison

The [calendar](../../../Rule30/HiddenTileIvyCalendar.lean) compares complete
turns one table traversal apart, including single-edit histories.
On the two nonempty all-one tapes, 1 and 11, the hidden reserve
does not change any site-0 sample.

For an initially nonempty trajectory confined to ε, 1 and 11,
let p be the number of instructions. The [comparison proof](../../../Rule30/HiddenTileIvyUnary.lean)
shows that failure at local time t is possible only at t = 24483,
24517 or 24616. It occurs there precisely when the earlier tape
is nonempty and the later tape is empty. If N is the first empty
turn, [Loaded.clockStart](../../../Rule30/HiddenTileIvyFirst.lean)
dates the first disagreement at

    P · max(N, p) + 24483.

No disagreements occur on an infinite nonhalting run. The
comparison lag Pp depends on table length. The empty word and
the single-step duration P work unchanged across the family.
The register in these examples carries at most two symbols.
