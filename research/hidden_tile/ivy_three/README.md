# Three readings of the XOR register

Watch site 0 of the [Ivy loop](../ivy/README.md) at ticks
t, t + 194945 and t + 389890. Slide that test one tick at a time
from startup. Accept **110** or **101**. No turn counter or starting
phase is needed.

With the XOR update, a match occurs exactly when t = 194945k + 24483
and the raw child generated on turn k is marked. This works for
all four initial pairs. The last reading arrives at 194945k + 414373.
Each comparison is external and fixed in size. It describes the
physical trace of a two-bit register with recurring feedback.

## Why it works

The [clock proof](../ivy_clock/README.md) confines differences
between turns to three phases. The XOR operation sends (A,B) to
(A XOR B,A). It cycles through 10, 11 and 01, and fixes 00.

* At 24483 the first bit is A. The next two readings differ exactly
  when A is one.
* At 24517 we see its complement. If the next readings differ,
  the first reading here is zero.
* At 24616 the zero state is distinguished from the other three.
  That distinction never changes on an unedited XOR orbit.

At every other phase all three bits agree. For arbitrary maps and
single diagnostic changes use the [longer word](../ivy_alarm/README.md)
instead.

## Why two samples fail

Already on input 10, no fixed predicate of two readings of site 0
at a fixed gap can identify **every** marked turn at its exact
date. This allows any constant reporting delay and any discarded
startup interval. For each candidate pair, either it occurs at the
same phase on all turns, or it occurs at two distinct phases after
startup. In the first case the candidate accepts too many turns
because the marks repeat 110. In the second it accepts too many phases.

This lower bound concerns exact dating at one site on this orbit.
It leaves open tests of mere existence, other sites, other encodings
and alarms for a general tag program.

## Shorter history for 00 and 10

When B starts at zero, read at s, s + 3 and s + 194945. Accept if
the middle bit is one and the endpoints differ. Every match has
s = 194945k + 219428 for a marked child on turn k, and conversely.
The report completes at the same tick with one period of history.

## Reproduce the proof

```sh
lake build Rule30.HiddenTileIvyShortFast
```

See [threeProgram](../../../Rule30/HiddenTileIvyThree.lean),
[optimal](../../../Rule30/HiddenTileIvyShortOptimal.lean) and
[quickDecode](../../../Rule30/HiddenTileIvyShortFast.lean).
