# Four fixed readings for an empty queue

A stationary observer at site 0 can recognize an empty register
from four bits, for **any** sequence of control maps on the
[Ivy machine](../ivy_fifo/README.md). A fifth bit tells whether
the tape just became empty. Slide the same test over every tick.
No program length, table position, command time or decoded tape
enters the test.

Write `s(t)` for site 0 at tick t. The match starts with the
first sample. Its result is available at the last sample.

```python
def empty(t):
    return s(t) != s(t+101) and s(t+152905) != s(t+153006)

def just_emptied(t):
    return s(t) == 1 and empty(t+194945)
```

For a first empty step q > 0, `just_emptied` matches **once**,
starting at 194945(q − 1) + 24616. Its last reading is at
194945q + 177622. If the initial tape is already empty, `empty`
catches that at the first turn and subsequently, while
`just_emptied` stays silent. A run that stays nonempty forever
never matches either test.

## Why it works

Each turn lasts P = 194945 ticks. Relative to its tick 24452,
compare the sample at offset u with the one 101 ticks later.
Call a disagreement a pulse.

* The last possible data pulse, at u = 164, occurs exactly on empty.
* No pulse occurs from 165 through 153068.
* Every turn has a pulse at 153069. The first ray just outside the
  periodic region disagrees with its periodic continuation when
  it reaches a known receiver bit. Its two neighbors still agree,
  so XOR preserves the discrepancy back to the observation. See
  [the boundary calculation](../../../Rule30/HiddenTileIvyRim.lean).

Those two pulses are 152905 ticks apart. Any earlier data pulse
would place its partner in the quiet interval. Any pulse from
153069 onward would put its partner in the **next** quiet interval.
Starts before the first data window also fail this check.
[Lean checks every possible alignment](../../../Rule30/HiddenTileIvyInterval.lean).
At offset 164 the actual bit is high for all three nonempty states
and low for empty. One sample from the previous turn therefore
identifies a [fresh transition](../../../Rule30/HiddenTileIvyLanding.lean).

## What this buys us

[Four tapes](../../../Rule30/HiddenTileIvyFifoLanding.lean) fit directly into
the returning two-bit register. The same five readings work for
[Gap](../../../Rule30/HiddenTileIvyGapLanding.lean), where a generated one
waits behind 2n+2 zeros. Its [controller](../ivy_gap/README.md)
has 2n+4 phases. The queue can grow with n because the control
phase supplies its remaining length. General binary data still
require a different storage path.

If a control cycle has a known length p in turns,
[three samples](../../../Rule30/HiddenTileIvySparse.lean) suffice to detect
a drop somewhere across a comparison. Require 1, 0, 0 at offsets
0, 2 and Pp. For the four-tape installation this matches once for
each k from max(0, q − p) through q − 1, at Pk + 24616. A fourth
sample, a zero at offset P, selects just the final k.
[Timing proof](../../../Rule30/HiddenTileIvyFalling.lean) ·
[Variable lag on Gap](../../../Rule30/HiddenTileIvyGapTrip.lean).

These are physical patterns of an unedited Rule 30 orbit. They
cover the stated installations. The [general queue](../../compass_queue/overview/README.md)
still needs a way to carry its runtime halt flag to a local alarm.
