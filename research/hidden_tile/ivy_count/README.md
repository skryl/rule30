# A unary queue whose peak grows with the program

[Peak.experiment](../../../Rule30/HiddenTileIvySummit.lean) uses the ordinary
cyclic tag program

    n copies of 11, then n+1 copies of ε, then one more 11

on two tapes, 1 and 111. The maximum tape sizes are n+1 and n+3.
The same site-0 word of length 42251 detects exhaustion for all n.
One source step always takes P = 194945 ticks. No prior simulation
of either input supplies the program.

| Input | At source step n | At step 2n+1 | Later behavior |
| --- | --- | --- | --- |
| 1 | n+1 ones | empty | stays empty |
| 111 | n+3 ones | two ones | returns to 111 and repeats |

The full input runs a site-0 clock of period P(2n+2) forever.
On the short input the first failed comparison at this lag comes
at P(2n+2) + 24483. The [empty word](../ivy_fifo/README.md)
on the short input starts at Pk + 24517 for **every** k ≥ 2n+1
and at no other time. It never occurs on the full input.

## Where the length lives

The tape is compressed. A two-bit physical packet carries a reserve,
and the phase of the cyclic table determines a common height.
For phase r in 0 through 2n+1, use

    H = r+1               for r ≤ n
    H = 2n+1−r            for r > n.

Read sites 16860 and 16863 at the start of each turn. A packet
11 means H+2 ones, 10 means H ones, and 00 means empty. All
nonempty tapes in this family consist entirely of ones.
The phase is needed to reconstruct the length. Detecting the
empty tape uses the stationary word alone.

The [controller](../../../Rule30/HiddenTileIvyHeight.lean) sees only the
current and next appendants. The short packet becomes empty on
the last deletion before a double write. The full packet stays
full. This rule uses the special shape of the table. The height
appears in the proof of the [cyclic tag step](../../../Rule30/HiddenTileIvyCount.lean)
and in the external tape decoder. It is absent from the control
map and the site-0 detector.

## What a lost write does

[Loaded.action](../../../Rule30/HiddenTileIvyCounter.lean) uses the actual
child sample at site 1733, tick Pk + 16075, to decide whether
to append the instruction to the old tail. This sample comes
from the [singleton test](../ivy_alarm/README.md) of the
current head. On a copy of the full trajectory, flip either
that generated cell or the writer at site 1640, tick Pk + 15977.

[Loaded.kept and Loaded.replay](../../../Rule30/HiddenTileIvyChannel.lean)
prove that H+1 older ones survive this turn and every subsequent
tape follows the source restarted on that exact suffix at the
next instruction. Dropping an empty appendant leaves the queue
running forever. Dropping a double write loses two symbols.
The tape then empties at the next visit to phase 2n+1, even if
the lost write was on a much earlier rising part of the cycle.
[Peak.changes](../../../Rule30/HiddenTileIvySummit.lean) gives all the
site-0 report dates for every such single change.

The peak is unbounded **across** the family. For each fixed
program the queue size is bounded. The mutable packet still has
only two bits. The construction does not store independent
symbol values at arbitrary queue positions.
