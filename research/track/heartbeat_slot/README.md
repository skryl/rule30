# Two stationary clocks cannot reserve their disruptions for Queue

On any Rule 30 row with a leftmost black cell, **at most one
stationary column** can run periodically except for disruptions
near sparse command times. Each column may use its own period, phase,
arming time, timing tolerance and command schedule. A silent period
can restart at a different phase after every command.

This strengthens the [raw level bound](../heartbeat_signal/README.md).
It applies to an individual orbit of the
[literal-input machine](../../../Rule30/TrackOriginLiteral.lean), even
though separate inputs no longer share a master. It does not say
that the exceptional column exists.

[Counting](../../../Rule30/TrackHeartbeatCover.lean) ·
[Single-column limit](../../../Rule30/TrackHeartbeatUnique.lean) ·
[Literal example](../../../Rule30/TrackHeartbeatLiteral.lean) ·
[Joint intervals](../../../Rule30/TrackHeartbeatSlot.lean)

## What is being reserved?

For period p > 0, a disruption at t means that the raw samples at
t and t+p differ. After a finite warm-up, require every disruption
to be within some fixed W ticks of an allowed date f(j). No date
has to carry a disruption. The dates are nondecreasing and must
satisfy

    8^j ≤ D · f(j+1)   for all j

for some constant D. This permits both original Latch clocks and
the new input-specific Script clock. Its exact
[read dates](../../../Rule30/TrackOriginClock.lean) include both an initial
offset and a time expansion that depends on the input.

On the Script row, `literalStray` gives arbitrarily late occurrences
of each level at every fixed pin outside those windows.
`literalPair` gives arbitrarily late disruptions of one of any
two proposed rhythms away from all genuine read dates.

## Why two different schedules still fail

For any two columns and proposed periods, the
[finite strip bound](../heartbeat/README.md) gives a constant C such
that every interval [s,2s+C] contains both samples of some
disruption. The constant depends on the two positions, periods and
initial western edge.

Suppose the union of two sets of date windows covers at least
one tick in every such interval after arming. Start beyond the
previously counted dates plus the larger tolerance W. That interval
must contain a hit near a new date of one of the schedules. If the old
dates were all at most u, the next counted date is at most 2u+C′.
Iteration gives an upper bound K·2^n after counting n dates.

After 2j+1 dates, one schedule has supplied at least j+1. Thus
the smaller of the two dates at index j is bounded by 2K·4^j.
This contradicts the eightfold lower bound. In fact, there are
arbitrarily late full test intervals completely free of **both**
sets of permitted windows. The two physical samples witnessing
a mismatch are inside that free interval.

## Scope for the sender

* One fixed column on one row remains possible. Two columns with
  unrelated nonperiodic silent histories can still carry a marked
  word. A periodic western exterior containing black cells has no
  leftmost black cell.
* On the ten shared-reference installations, translating a stationary
  receiver back to master coordinates only enlarges its tolerance by
  a finite amount. Two successful installations must align exactly.
  [Unboundedly many live controls](../../../Rule30/TrackHeartbeatExternal.lean)
  fail for every fixed station, even with distinct periods and clocks
  per input.
* None of these arguments assumes that the moving clock is already
  emitted at a stationary site.

## Reproduction

```sh
lake build Rule30.TrackHeartbeatSlot
python3 -m research track_heartbeat_slot
python3 -m unittest discover -s tests -p test_track_heartbeat_slot.py
```

The replay uses two small literal Latch examples. It searches
finite prefixes of their external schedules, jumping over blocked
intervals and requiring an unused future date in both prefixes.
It replays an early witness on the actual row, with a separate
scalar check in the tests. The much later interval uses schedule
arithmetic alone. The general statements above are Lean theorems.
