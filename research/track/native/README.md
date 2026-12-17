# Literal head collisions on distinct finite inputs

[Native](../../../Rule30/TrackNativeResult.lean) keeps [Seed's raw input](../seed/README.md)
and removes the stream of remembered reference pairs. The observer checks
for interruptions of literal high pairs on one orbit. Every generated
queue symbol and its complement occur as single raw Rule 30 bits, each
formed by a collision. The first of these bits can arrive long before
the stationary receiver acts.

**The halt report still uses an external observer.** Scheduling the
sweeps, counting occupied positions, remembering prior interruptions
and recognizing the active command are separate from the binary
Rule 30 dynamics. In particular, new interruptions also occur when
the interpreter runs forever. An unconditional first-low or first-new
alarm gives false positives.

## Sparse sweeps

Let n be the nonzero initial queue length, and K = n+2. Keep both
exteriors blank. Put highs at ±K and tape bit i at −i as before.
At each positive age a divisible by 8ⁿ, begin a sweep at q = a−K.
Read just q on the launch row. At elapsed m ≥ 1 read q−m+1
and q−m in that order. Every earlier observation is high up to the
first low. It occurs by elapsed a.

The [scan theorem](../../../Rule30/TrackNativeSweep.lean) locates this low at
zero-based offset Dⱼ−2K for j the number of factors of two in a.
Dⱼ is [Seed's depth](../../../Rule30/TrackSeedClock.lean) for this particular
input. By the [width bound](../../../Rule30/TrackNativeWidth.lean), Dⱼ ≥ j+3
for j ≥ 3. Thus Dⱼ ≥ 2K on every admitted sweep. The expected
reference bits are exactly the advancing left edge of a finite seed.
At the launch it is high and at every later tick the leading pair
is `11`. No copy of the reference history travels with the observer.

A moving latch at each offset remembers whether a previous admitted
sweep ended there. The interrupted sweep sets two flags.

* High means it passed a multiple of three occupied positions.
* Fresh means its endpoint was unoccupied.

The [count](../../../Rule30/TrackNativeCount.lean) starts at rank 3n, so the
flags match those from Seed. The packet continues west to −K at
generation 2a. A reflection returns it to zero at 2a+K.

The other ages bypass the sweep. A [bank of n dividers](../../../Rule30/TrackNativeDivide.lean)
retains odd/even at the first stage that drops an age, giving the high flag.
Fresh is forced low. The omitted fresh pulses all precede the startup
selection. The bank travels east with the sweep origin. Its first stage
is n−1 places ahead. Adjacent stages pass messages to the next generation
at the same lab position. The replay initializes the pipeline with its
first n−1 messages and corresponding residues, using only n.
The observer still delivers one packet every two ticks to the
[stationary receiver](../cable/README.md).

## Physical collisions

Number commands from k = 0. Whenever k ≥ n and the queue is nonempty,
let A be its launch age, F = 8ᵏ, b its head and d = D₍₃ₖ₊₁₎−2K.
At a = A+F the raw row on [q−d, q] is precisely

```
complement of b     d−1 zeros     1
```

The ends move toward one another through zeros. On the next tick
after they become adjacent or separated by one zero, the western
value is complemented by Rule 30. At generation a+⌈d/2⌉ the literal bit
at q−d+⌈d/2⌉ is b. A second trial at A+3F produces the opposite bit.
The [impact theorem](../../../Rule30/TrackNativeImpact.lean) allows arbitrary
exteriors. Flipping the western entrance alone changes the result.
The [trial theorem](../../../Rule30/TrackNativeTrial.lean) links these local
facts to the actual run with no edits. The observer can use the first
low and occupied positions without explicitly locating both impacts.

At any selected launch A for k ≥ n, a new interruption is equivalent
to an empty queue. [Lean proves](../../../Rule30/TrackNativeAlarm.lean) this
for every queue word. The [result module](../../../Rule30/TrackNativeResult.lean)
proves eventual external output iff halting for every nonempty input
and cyclic program. On the fixed interpreter, every encoded halting
two-counter instance gives exactly one report time. Every nonhalting
instance has no report and has both impacts at every k ≥ n. This is
a theorem about the event protocol. It does not certify the Python
implementation or realize the observer inside Rule 30.

## Replay

```sh
make orbit_fast
python -m research track_native
python -m research track_native --literal --until 500
python -m unittest discover -s tests -p 'test_track_native.py'
lake build Rule30.TrackNativeResult
```

With cyclic rules `0` and `10`, the accelerated and scalar runs agree
through generation 66,000. Each entry below gives the raw generation,
site and bit for the first generated command. The final column is
the external output time at site zero.

| Tape | First impact | Complement | Output |
| --- | --- | --- | --- |
| 01 | 2565, 2551, 1 | 2693, 2679, 0 | 65554 |
| 11 | 19843, 19833, 0 | 19971, 19961, 1 | None through 66000 |
