# A local divider for the two-counter observer

The [occurrence detector](../valve_learn/README.md) clocks the scanner,
setup waits and writer from live Rule 30 observations. Its smallest
private memory requires a [global firing test](../valve_learn_optimal/README.md).
A slightly larger implementation gives **one exact output per tick**
using synchronous nearest-neighbor updates, including on irregular input.
Only the first stage receives the current observation.

## The three bits in a stage

For a positive protected width `w`, latch the first observation as the
anchor. Use `k = w − 1` initially zero stages numbered from zero. Each
holds a digit `b`, upward carry `u` and downward ready bit `r`. At each
following observation the root event is equality with the anchor.
Let `lo` be the old upward carry from the previous stage, or the event
at stage zero. Let `hi` be the old ready bit from the next stage, or
true at the far boundary. Every stage updates simultaneously.

    b' = b XOR lo
    u' = b AND lo
    r' = (b XOR lo) AND hi

The pulse uses the old root bits and the current event. It is
`event AND b₀ AND hi₀`. For zero stages it is just the event. Width
zero skips the anchor and always fires. The reset tick always fires.
The bottom ready and top carry can be ignored. With all stages present
the implementation reserves `1 + 3(w − 1)` bits at positive width.
Resetting a line initializes its private bits to zero.

## Why the answer is immediate

The old digit at stage `i` sees the event count delayed by `i` ticks.
The downward path contributes another `i − 1` ticks for positive `i`.
So the root reads the current lowest digit followed by digits delayed
by `2i − 1` ticks. Whenever the lower `i` digits are all ones, the latest
wrap of those digits was at least `2^i − 1` events ago. At most one
event occurs per tick and `2i − 1 ≤ 2^i − 1`, so digit `i` is correct
whenever it matters. Lean proves this by induction through the digits
for every Boolean stream, without assuming any period.

Thus replacing every clock preserves the same launch, acceptance and
alarm times. On a calibrated Rule 30 trajectory the anchor symbol occurs
exactly half the time in one period and recurs at the final tick. The
clock therefore emits at every multiple of `2^w` from the anchor.

The line is **external**. Radius one refers to the array of clock stages.
Simultaneous reset, path assignments, routing and the arithmetic
controller are still supplied by the observer. The theorem does not
embed this bidirectional array into the one-way moving Rule 30 frame.

## Certificates and checks

All Lean names are in `Rule30.Two.Six.Valve.Learn.Parallel`.

| Module | Result |
| --- | --- |
| [Parallel](../../../Rule30/TwoSixValveParallel.lean) | `lookback` justifies all stale digits |
| [Line](../../../Rule30/TwoSixValveParallelLine.lean) | `local_step`, `local_answer`, `digits` |
| [Ready](../../../Rule30/TwoSixValveParallelReady.lean) | `collects`, `immediate` for any event stream |
| [Clock](../../../Rule30/TwoSixValveParallelClock.lean) | `equivalent`, `returns`, `bounded`, `three_lines` |
| [Replay](../../../Rule30/TwoSixValveParallelReplay.lean) | `scan`, `requested`, `replay` |
| [Result](../../../Rule30/TwoSixValveParallelResult.lean) | `visible`, `physical_iff` for all two-counter programs |

```sh
lake build Rule30.TwoSixValveParallelResult
python -m research two_six_valve_parallel --level 10 --ticks 65536
python -m unittest discover -s tests -p 'test_two_six_valve_parallel.py'
```

The example discovers a tap 25 sites behind the edge and counts 32
pulses. Python includes both single-tick updates and a time-column
replay of the same gates. Tests compare every ten-event stream through
five stages, all one-step states through three stages, long bursts and
pauses, and the scanner and writer on actual halt and increment seeds.
