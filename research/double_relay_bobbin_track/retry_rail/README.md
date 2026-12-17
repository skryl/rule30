# A predetermined moving reader that catches actual writes

On the [blank Queue encoding](../../compass_queue/overview/README.md), start an observer
at site zero. Every tick it goes one cell east except for isolated
one-tick holds. A geometric sequence fixes **all** those holds before
the input is chosen. The observer reads the actual high and empty
decision cells after they have been generated. It uses no comparison
with a reference clock bit.

[Rail.fixed](../../../Rule30/DoubleRelayBobbinTrackRetryRailAlarm.lean) gives
one fixed eight-rule table and one such trajectory for every encoded
two-counter program. After any cutoff there is a positive verdict iff
the program halts. Every sufficiently late verdict is then positive.

This is an external moving observer. Its path uses a clock, its tap
addresses are determined by the program, and its phase calculations
use unbounded integers. The clock and arithmetic are not built out of
Rule 30 cells. They impose no changes on the initial encoding. The
external observer makes no prediction of whether or when the program
will halt.

## Movement and timing

Let d be the number of header bits in Queue.data, P the strobe period
and L the longest appendant. On the installed programs d is positive,
so P = 2^(d+4). Define

    G(k) = P · 2^((L+2)k)

Hold exactly on entering ticks G(1), G(2), G(3), and so on.
[The clock proof](../../../Rule30/DoubleRelayBobbinTrackRetryRailTime.lean)
derives the hold times from the two constants d and L. In the interval
G(k) ≤ t < G(k+1), the observed site is t−k. The initial segment before
G(0) also has site t. The lag grows without bound and is logarithmic
in time. The path escapes the [bounded-lag
obstruction](../../compass_queue/diagonal/README.md).

At ray k the physical bit repeats every P · 2^k ticks on this row.
[Rail.echo](../../../Rule30/DoubleRelayBobbinTrackRetryRailEcho.lean) proves
that block k can replay every phase. In particular, at each tick

    G(k) + r · P · 2^k + k

the moving observer sees exactly what site zero saw at tick k.
Every r from zero through 2^((L+1)k) works. This reproduces the
entire [sparse stationary input stream](../retry_sparse/README.md)
in chronological order, with many copies available. The direct
detector below does not need that stream's bit calibration.

## Direct commands, including generated data

For command n put j = 3n. Let N be its nominal Queue opening in
ordinary ticks. The two decision rays are tap j+1 and tap j+2.
For rank i put k = −q.tap(i), using the panel determined by the
program. Here k > i and k increases strictly with i.

| Rank | Signal emission E | Observation tick |
|---|---|---|
| j+1 | N + P · 2^j | G(k) + r · P · 2^k + E mod (P · 2^(i+1)) |
| j+2 | N + 3P · 2^j | G(k) + r · P · 2^k + E mod (P · 2^(i+1)) |

Only E is reduced modulo the indicated period. Different rays may
use different retry indices r. Each signal is read at site t−k at
its observation tick t.

Read the two bits in order. The first low means a high head. A high
followed by low means a low head. Two highs mean empty. The clock
comparison, right-half reconstruction and replay of earlier columns
are unnecessary. [Rail.carried](../../../Rule30/DoubleRelayBobbinTrackRetryRailTime.lean)
proves something stronger than equality of Boolean answers. From
n equal to the original length onward, **both emissions precede the
entire receive window**, without a final horizon. The receiver reads
each actual signal exactly one site east per tick of flight, on the
same orbit. This addresses the timing limit for the fixed site.

The nominal opening and tail address are updated from the received
head and the program table. Until the original length is known, the
[reader](../../../Rule30/DoubleRelayBobbinTrackRetryRailReader.lean) keeps the
symbolic extension register from the sparse method. The integer can
encode all pending appends. It reserves a provisional phase and a
candidate end-of-input phase on each ray. Two retry indices per ray
give four samples in strict chronological order. At the first original
end, the second pair yields the actual current head. Only two samples
are needed on every subsequent command.
[Rail.order4](../../../Rule30/DoubleRelayBobbinTrackRetryRailOrder.lean)
proves the reservations are strictly ordered before the next command.
[Rail.causal](../../../Rule30/DoubleRelayBobbinTrackRetryRailAlarm.lean) proves
the decision and register update by the prescribed window end.

Any two increasing retry indices in the allowed range work per ray.
There are at least 2^k+1 copies per ray. This is a growing finite
retry budget. The cofinal theorem allows arbitrary omissions of
**verdict checks**, with the chosen readings for the underlying
reader still supplied.

## A generated signal and its intervention

For the rule appending `0`, use initial input `1`. The program writes
a zero, reads it and exhausts the queue. Here P = 64, L = 1 and the
default final retry index is 1.

| Command | Recorded bits in chronological order | Verdict |
|---:|---|---|
| 0 | 0000 | 1 |
| 1 | 1110 | Generated 0 |
| 2 | 11 | Empty |

The last signal at command 2 is physically high at tick 15936,
site 15899. It reaches the observer in block 37 at

    t = 2^117 + 2^43 + 15936
    site = t − 37

Clearing just that high changes empty to low. Every earlier block
agrees. [Rail.flips](../../../Rule30/DoubleRelayBobbinTrackRetryRailEdit.lean)
proves that **every tick of the selected block** changes, including
every possible retry. This follows because the observer travels
with the rightmost difference for the whole block.
[Rail.extinguish](../../../Rule30/DoubleRelayBobbinTrackRetryRailSwitch.lean)
proves the resulting decision change. It is a diagnostic intervention,
with no claim about validity of arbitrary subsequent edited states.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryRailSwitch
python3 -m research double_relay_bobbin_track_retry_rail
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_retry_rail.py
```

[The Python replay](double_relay_bobbin_track_retry_rail.py) checks
the exact return of the **whole retained row** on or east of the
measured ray by ordinary Rule 30 iteration. Only then does it skip
complete cycles to reach the very large observation times. The edited
orbit is checked separately. Exact cycle reduction avoids a
tick-by-tick run up to 2^117.
[The tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_retry_rail.py)
independently recheck both direct emission values and reduced-phase
cells, include a real eight-phase example, and feed the interpreter
from the ordered raw sample log alone.
