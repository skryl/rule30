# A single live threshold and an indefinitely repeating HALT

Fix a CM2 table, entry, baseline X and Y, and finite horizon H.
Two eastern input cells at 2568 and 2570 choose between X and X + 1.
Only those cells vary. Their AND appears at 2562 after 13 ticks.
The [held bit](../../../Rule30/BobbinRelayLatchOrbit.lean) returns
inverted at 4653 at every stage until the first accepted test.
There is no clock deadline for retention.

Every candidate that needs the separating comparison uses the live
bit. The rule is simple for a displacement d. If X + d = 0, testing
whether X + bit + d is positive reads the bit. Otherwise the result
is independent of that bit. This eliminates every western copy of
the separating comparison. The remaining operands and instructions
still have repeated tests.

The [compiler](../../../Rule30/BobbinRelayLatchCounter.lean) asks
only about a **first** HALT at each stage 0 through H. One success
enters a physical latch. Thereafter it ignores the contents of all
later tests. After stage H every batch is empty forever. The station
continues cycling on its initially installed periodic exterior.

| Latch state before an empty batch | After reset | After swap | After intake | After release |
| --- | --- | --- | --- | --- |
| Live 0, packet 3 | 3 | 7 | 0 | 3 |
| Live 1, packet 7 | 7 | 3 | 1 | 7 |
| HALT, packet 4 | 2 | 6 | 6 | 4 |

The same horizontal detector and vertical word at site −850 keep
working. A latched machine gives a fresh match every **278,148**
ticks after the finite prefix. Both detectors stay silent forever
on a bounded rejection. The release dates during the prefix are
given by [the timing theorem](../../../Rule30/BobbinRelayLatchAlarm.lean).
The smoke test is `lake build Rule30.BobbinRelayLatchCounter`.

The [single-site test](../../../Rule30/BobbinRelayLatchSwitch.lean)
is independent of the CM2 interpretation. If both possible live
values have reached a stage without latching, flip just 4653 at that
stage on a diagnostic copy. Every subsequent detector reading
matches the alternate branch. The [same controller](../../../Rule30/BobbinRelayLatch.lean)
can repeat any final batch, including one that continues to test its
live bit. The ordinary machine uses no edits.

The western exterior is fixed across the four settings of the two
raw input bits for the given [eventually recurring sequence](../../../Rule30/BobbinRelayLatchFeed.lean).
Its period may depend on the table, baseline counters and bound.
The finite prefix only verifies the installed budget. Indefinite
retention and repeated alarms do not extend it.

## Why a fixed command ray alone cannot solve the general problem

Suppose the rest of an input is reduced to a finite state and an
entry date in one fixed computable instruction stream, with a
synchronous update at each date. Allow the entry date and state to
depend computably on the input. An alarm at any date depends only
on that date and the current state.

For each date n let S(n) be the subset of states from which an alarm
will ever occur. If A(n) is the set that alarms now and f(n) is the
update then S(n) = A(n) ∪ f(n)⁻¹(S(n+1)). Consider the computable
tree of all finite lists of subsets satisfying these equations
between successive entries. The last subset uniquely determines all
earlier subsets. With m states there are therefore at most 2^m
nodes at every depth and at most 2^m infinite paths.

Each infinite path, in particular the actual S, has some finite
prefix separating it from the other infinite paths. Starting with
that fixed prefix, compute the next subset by enumerating successively
deeper finite extensions until only one next subset still occurs.
All wrong choices eventually die out by finite branching. Hence S is
computable for this fixed stream, even if a separating prefix is
unavailable uniformly from the stream description. One such stream
cannot recognize an undecidable halting language through this
interface. This argument leaves open a growing physical store or
an input that continues to modify or steer the command supply.
