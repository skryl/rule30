# The direct reports escape every slower eastward path

[Twin's calendar](../twin/README.md) fixes the binary command numbers for
all inputs. The [implementation](../../../Rule30/PentaPulse.lean) uses one fixed
five-appendant source. [Pulse.observe](../../../Rule30/PentaPulseRead.lean)
observes its scheduled heads on a literal Rule 30 orbit, using the
existing externally timed moving reader.

No fixed site can see all the direct contacts. More generally, consider
any path whose position at laboratory time t is at most b + (1 − 1/k)t,
with fixed integer b and positive integer k. At every scheduled report
of index j ≥ max(b,k), the natural physical head sample is strictly
east of that path. This holds for every program and input.

There is also a causal delay bound. At a report of index j and physical
time T, make any diagnostic edit at the reporting cell, to its east,
or up to r positions to its west. At a fixed site z with z + r ≤ j,
the edit cannot be detected even after a further (1 − 1/k)T ticks for
any positive k ≤ j. [Pulse.diagnostic](../../../Rule30/PentaPulseEscape.lean)
compares the two actual evolutions and allows simultaneous edits
throughout this region.

This bound concerns the direct moving taps and signals newly sent
from them. It leaves open earlier information at a stationary site,
different carriers and relays with longer delays.

## Proof

Every high command appends at least one bit. At a sweep boundary
carrying a given number of highs, that many bits must still be
present through the last tick of the sweep. Each old high either
survives or has emitted its children, which wait behind the remaining
old word. [Mass](../../../Rule30/PentaPulseMass.lean) proves this also for the
cut seven places from the end used by the calendar.

At report j the queue length L satisfies

```
L ≥ 527 · 4 · 4^j.
```

[Width](../../../Rule30/PentaPulseWidth.lean) proves the estimate even for the
zero commands during alignment. After those zeros, it follows from
the constant frame width and the two symbolic scans.

Write n for the binary command number, P for the board strobe period
and M = 2^(4^j). Opening this command takes at least P · 2^(3n+2L)
ticks because each raw queue symbol contributes a base-eight digit
of four or six. On the other hand, tap r is already high at time
P · 2^r + 1. The left edge cannot pass westward faster than one cell
per tick. Thus the tap's offset behind the eastward light front is
at most 2P · 2^r + 2.

For any r ≤ 3n + L and any physical time T at or after this opening,
[Pulse.swept](../../../Rule30/PentaPulseCone.lean) places its site X in the range

```
T − T/M + M < X < T.
```

Here the upper bound follows separately from `tap_bounds`. The range
covers the entire first third of the tape's data rays, including the
actual head and all later visits on that ray. This sharpens the
[earlier drift calculation](../../compass_queue/binary_drift/README.md) for this
particular growing family. The [escape and delivery
bounds](../../../Rule30/PentaPulseEscape.lean) then follow from integer arithmetic
and the ordinary Rule 30 light cone.
