# Local timing for both queue operations

[Orbit](../orbit/README.md) writes through temporary echoes.
[Ripple](../ripple/README.md) adds an adjacent chain of filters for
the pop. Here a single tag walks out and back along those filters
for both operations. It never travels beyond its selected station.
It moves one site per tick, sometimes pausing for arrivals. There is
no echo lane.

[Result](../../../Rule30/QueueDialRidgeResult.lean) proves that the
receiver selects the same unique halt report as Ripple for every
compiled CM2 instance. At age X, each tag stays within positions q
satisfying **2^q < 2X**. Thus the command-processing part of this
external reader uses logarithmic space in the elapsed packet age.

**The claim is about the external controller.** The [comparison
network](../kite/README.md), its eastbound latches and the scout
still range over an unbounded part of the field. The filters occupy
unbounded space too. The temporary bits described below can hold the
low binary digits of the entire encoded queue age during a write.
The construction leaves the Rule 30 field untouched and does not
supply an intrinsic halt detector.

## Outward trip

Use the same physical packets and [filter chain](../ripple/README.md)
as before. A tag starts at site zero on the age-X packet. At every
site check the local history **before** consuming any simultaneous
pulse. The [turn tests](../../../Rule30/QueueDialRidgeSearch.lean)
are different for a pop and an append.

* On a pop, turn at the first station marking the current arrival.
* On an append, turn at the first station with no prior arrivals.

At each station passed, store one bit recording whether the previous
pulse was held here. If there was no previous pulse, store zero.
The [cache calculation](../../../Rule30/QueueDialRidgeCache.lean)
uses the first and third previous colors in the site's four existing
history slots.

## Turn and return

At the chosen site q, take the first arrival on or after reaching
it. Wait k more arrivals there, using only the following table.

| Operation | k | Age increase |
|---|---:|---:|
| Pop a one | 0 | 8H |
| Pop a zero | 8 | 10H |
| Append a zero to a live tail | 2 | 4R |
| Append a one to a live tail | 4 | 6R |
| Append a zero to an empty tail | 0 | 4R |
| Append a one to an empty tail | 1 | 6R |

Here H = 8ⁿ for pop number n and R = H · 8^length(v) for the
current queue v at the start of a write. After deletion use the
updated H. Only the proof uses these numerical widths.

Move back one site per tick. At each lower station consume and
clear its saved bit. Wait for one more pulse there if it was zero
or two if it was one. At site zero wait two additional pulses to
finish. A turn at site zero goes directly to those last two waits.

## Why the phase returns exactly

In virtual packet ages, the physical colors reaching station j
come from multiples of 2ʲ. Each arrives j ordinary ticks after its
original receipt at zero. The outward tag has the same delay. Thus
the number of arrivals strictly before the tag is

```
p(X,j) = floor((X − 1)/2ʲ).
```

A previous pulse was held exactly when this number is odd. The
stored bit is therefore bit j of X − 1. Let Y = X + (k + 2) · 2^q.
For each crossed site j < q, bit j of Y − 1 equals the saved bit.

[Trip](../../../Rule30/QueueDialRidgeTrip.lean) proves that the
tag leaves the turn site on local pulse number p(Y,q) − 1.
For a downward hop from j + 1 the arrival is two ordinary ticks
after the corresponding pulse at j, strictly before the next one.
The next one or two pulses give exactly p(Y,j) − 1 because

```
p(Y,j) = 2 · p(Y,j + 1) + saved_bit(j).
```

[Back](../../../Rule30/QueueDialRidgeBack.lean) inducts down to
site zero, which is then at age Y − 2. The two final arrivals
give Y. The [queue proof](../../../Rule30/QueueDialRidgeQueue.lean)
covers the boundary cases. With a live tail the first unused site
has period R, including X = R. An empty tail has X = 2R, so the
first unused site has period 2R. The smaller waits in the last two
rows compensate for that change.

## Replay

```sh
lake build Rule30.QueueDialRidgeResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_ridge
python3 -m research.queue_dial.ridge.queue_dial_ridge
```

The replay updates physical bits, filters, stored bits and tags on
ordinary ticks. It uses a separate queue interpreter and native
field runner after observation. Input `1` with the single rule
`0` reaches seven sites and checks all 775 rows. Two generated
symbols with rules `01, ε, ε` or `10, ε, ε` reach ten sites
and halt at tick 6,150. Each longer run checks 102 complete rows.
