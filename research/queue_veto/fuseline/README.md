# A one-cell relay for a choice of delays

Suppose site `s` is low and every site to its west is in the
period-143 Flare background, with phase 66 at `s`. The background
alone would be high there. **All eastern sites are free.** Under Rule 30
the column at `s-13` first ends in `010` at tick 26. It now has the
same low cell and the same western background as the sender.

[Relay](../../../Rule30/QueueVetoFuseLineRelay.lean) proves this for every positive
number of hops. The column at `s - 13 k` first reports at `26 k` and
restores the interface on that same tick. A [five-cell invariant](../../../Rule30/QueueVetoFuseLinePath.lean)
checks both possible new eastern bits at each of 26 phases.

## A delayed choice

Take positive integers `n` and `u < v`. Start with the background
`Flare.bit (38+i)` and two pins.

| Initial site | Value |
| --- | --- |
| `597 + 858(n+u)` | Low to take the early path, high to wait |
| `597 + 858(n+v)` | Always low |

The eastern continuation is free from 27 sites beyond the second pin.
The two initial rows differ at only the first pin. At `T = 1716n` the
site `600 + 858u` holds the choice with its whole western side intact.
The receiver at 600 first reports at `T + 1716u` or `T + 1716v` and
the next receiver at 587 reports 26 ticks later. A continuous three-bit
test at 600 suffices even if the choice and age are unknown.

[Contact](../../../Rule30/QueueVetoFuseLineContact.lean) also proves a diagnostic.
On the late branch change just the current bit at tick `T` to low.
That moves the arrival to the exact early date and restores the same
outgoing interface. Ordinary runs use no intervention.

For example, with `n = u = 1` and `v = 3` the two first reports are
at ticks 3432 and 6864. The diagnostic moves 6864 to 3432.
[Replay](queue_veto_fuseline.py) samples the full columns from tick zero.
[Tests](../../../tests/python/queue_veto/test_queue_veto_fuseline.py) include arbitrary short tails.

The delay ratio 1 to 3 matches a binary queue pop when no appendant is
written. The geometry fixes both candidate delays in advance. The relay
can keep propagating, but it has no mechanism for installing a fresh
conditional departure after each arbitrary queue transition.
