# Reading a command by comparing two lost beats

[Pulse](../pulse/README.md) gave a vertical test at each moving
tap. The same Octet orbit now supports a different readout that
**never calculates a tap**. It listens to two ordinary columns in
succession. The column where the heartbeat breaks sooner relative to
its own start identifies the actual head bit.

## What the observer does

Keep the two [Walker](../../../Rule30/ForwardLoomSpurWalker.lean) counters
for elapsed time and write extent. For command i, let T be the
[Pulse](../../../Rule30/TrackChimePulseRead.lean) start computed from the
current counters, and let p be the source period. The fixed scale
uses m = 12,500,000. Set

```
Q = p × 2^(3i + 1 + 12m)
R = 73,400,320
```

1. Start at time T. At the single column T − 1,048,576, compare
   tick T + R + u with T + u for successive u starting at zero.
   Keep the first u with a difference. Use 2Q as a timeout.
2. Repeat at start time T + 35Q and column T + 35Q − 1,048,576.
   Use the same test and timeout.
3. If the first waiting time is shorter, the command is high.
   If the second is shorter, it is low. The proof excludes ties.
   Feed this bit to Walker. For the external halt test, record a
   high at T + 70Q only if the first column won.

The observation windows do not overlap. Both finish before that
record date and the next command starts later. The phase modulo 35
survives the time changes. Three consecutive recorded highs at
phases 26, 23, 26 occur iff the encoded two-counter program halts.

## Why the comparison works

At the two start times the same tap appears with opposite departure
bits. The displacement and elapsed time are both 35Q. Each start
produces an exact translated copy of the western clock up to a
common, unknown age L. No vertical comparison at either column
fails earlier. At L exactly one column misses a beat. The bound on
tap depth puts this crossing before the two timeouts.

A separate diagnostic flips the real command cell at its first
emission. Its leading difference travels one cell east per tick,
reaches **both** columns at the same relative age L, and reverses
the winner. Every earlier compared value on both probes survives.
The autonomous orbit uses no edit.

## Scope and proof

The observer still computes dates, moves between columns, measures
waiting times and compares them outside the automaton. The phase
reader is external too. This theorem does not deliver the pulse to
one stationary alarm. Its fixed time multiplier is a proof bound.

* [Pair](../../../Rule30/TrackChimePulsePair.lean) proves complementary
  visits and time and distance bounds.
* [Race](../../../Rule30/TrackChimePulseRace.lean) proves the first-break
  comparison.
* [Cause](../../../Rule30/TrackChimePulseCause.lean) proves the single-cell
  diagnostic.
* [Observer](../../../Rule30/TrackChimePulseObserver.lean) gives the
  observer, the timing windows and the update proof.
* [Result](../../../Rule30/TrackChimePulseResult.lean) proves
  `Pulse.Pair.script` for the fixed eight-phase interpreter.
