# Pop timing from a local filter on the comparison stream

The [Orbit installation](../orbit/README.md) now supports a reader
with **no retained front or rear reflector**. It uses one temporary
echo lane for both pops and writes. A chain of neighboring stations
filters the actual comparison messages. Each station stores only the
last four colors that reached it.

[Result](../../../Rule30/QueueDialRippleResult.lean) proves exact
agreement with Orbit on every selected report, including the CM2
compilation. The physical field evolves without edits. All timing,
filtering and command selection remain external. The number of
stations reached over time, the distances in the temporary echo lane
and the spatial extent of the physical comparison network are all
unbounded. This construction does not provide an intrinsic halt
signal.

## A passive chain

Keep the full comparison color in addition to Orbit's two message
bits. The same scout sends this color on every fourth tick even
before the command receiver opens. [Light](../../../Rule30/QueueDialRippleLight.lean)
proves that color i modulo three arrives at site zero at ordinary
tick B + 6A whenever A = 2ⁱ(2k + 1). Every positive A contributes
one color. No color is emitted at age zero.

Number the filters from zero, with one step between consecutive
positions. At position q, let a, b and c equal q, q + 1 and q + 2
modulo three respectively. A filter has the same three phases
repeated in space. On arrival of a color do the following before
updating the local history.

* Forward it on the next tick if the current color differs from a
  or the second previous color equals b.
* Mark this arrival if its color equals b and the fourth previous
  color differs from c.

An absent history entry differs from every color.
[Filter](../../../Rule30/QueueDialRippleFilter.lean) verifies the
rules. [History](../../../Rule30/QueueDialRippleHistory.lean) proves
that blank ticks leave all slots unchanged.
[Cascade](../../../Rule30/QueueDialRippleCascade.lean) shows that the
positive arrivals at station q occur precisely at ordinary times

```
B + 6 · 2^q · j + q          j = 1, 2, ...
```

The forward rule retains exactly the even j. The mark is true
exactly for j congruent to two modulo four. The first possible
arrival at position q is B + 6 · 2^q + q. The chain therefore
uses only a logarithmic number of active stations by any finite
time. This bound applies to the filter chain alone.

## Canceling the round-trip travel time

On a live command of age X send a query to successive filters at
one site per tick. [Select](../../../Rule30/QueueDialRippleSelect.lean)
proves the first mark is at q = 3n on a low or q = 3n + 2 on a
high. The query never receives a station number. The chosen site
sends a reply immediately and a second reply after its next five
arrivals for low, or one for high.

Let S = B + 6X. Both replies include the same travel time 2q.
With m equal to five or one, their reception times are

```
T = S + 2q
U = S + 2q + 6 · 2^q · m
```

Release the 1/3-speed echo marker at S. Chase and return at full
speed upon receipt of the first reply. That reflection gives
2T − S. Repeat the reflection about U. The second return arrives
at S + 2(U − T), canceling 2q completely. [Echo](../../../Rule30/QueueDialRippleEcho.lean)
checks the first return is in time for the second chase, including
immediate first contact at q = 0. In packet intervals these delays
are exactly 10 · 8ⁿ on a low and 8 · 8ⁿ on a high.

At this point the lane is free. [Path](../../../Rule30/QueueDialRipplePath.lean)
uses Orbit's record-driven appends on that lane. The next command
sends a new query. No calibration from the previous command is
passed to it.

## Replay

```sh
lake build Rule30.QueueDialRippleResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_ripple
python3 -m research.queue_dial.ripple.queue_dial_ripple
```

The forward replay updates every gate, query and reply on ordinary
ticks. Independent checks use the native field runner and a separate
queue interpreter. On input `1` with the single rule `0` it checks
775 complete rows and reaches seven filter stations. Rules
`01, ε, ε` and `10, ε, ε` both empty at tick 6,150, using ten
stations. Each longer run cross-checks 102 complete rows.
