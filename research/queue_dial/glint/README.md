# Clocking a cyclic tag queue by sparse Rule 30 returns

An external observer can wait for actual recurrences of a few moving
cells on one continuous orbit. It discovers those cells on the fly.
Each operation ends after at most six positive returns. The observer
keeps neither a numeric delay nor either queue width. It uses the same
three high cells as [Anchor](../anchor/) and receives its first command
from the geometry of the input.

[Glint.exact, once and fixed](../../../Rule30/QueueDialGlintResult.lean)
prove one report at ordinary tick `2·8ⁿ` if the first empty queue occurs
at command n. Every translation of the same finite input gives the same
time. For the fixed [Penta source](../../penta/overview/) a report occurs
exactly when the encoded two-counter machine terminates.

**The external controller is essential.** It can sample distant cells
on the same row, retain ordered locations and save bits while appending.
Its spatial access and memory are unbounded. The selected snapshot can
distinguish every queue of the same length. These are scheduled reads.
They supply neither an internal Rule 30 gate nor a local halt word.

## Acquiring the probes

Place `1 0^B 11` on blanks, with B the body of the input. Here
`body([]) = 0` and `body(b::v) = 4 + 2b + 8 body(v)`. Let J be
the left high and M the distance between the two ends. Hence M = B+2.
Both ends have fixed local tests, including for `111`.

The opening probe starts two sites west of the right end, sees its first
high at tick B/2, passes J and opens the first command two sites beyond J.
This gives tick M. The path length itself gives this start time. All later
waits depend on the observed cells.

From tick one, follow the right edge east. A ray of depth z is z sites
west of this edge. Its reference bit is the initial bit at this depth.
Keep an ordered list of marked rays, initially empty.

1. Compare the marked rays with their reference bits, shallowest first.
   Stop at the first difference.
2. If they all agree, scan outward from just beyond the last mark,
   or from depth zero on the first tick. Stop at the first difference.
   This is a fresh ray.
3. Use the comparison result for this tick. Then mark the fresh ray,
   if any. The newly marked ray first joins the bank on the next tick.

[Search](../../../Rule30/QueueDialGlintSearch.lean) proves that the
selected ray is exactly the first difference of the entire row. For
positive t written as `2^i (2k+1)` it is ray dᵢ. These locations
strictly increase with i, and ray dᵢ first appears at tick `2^i`.
Thus at tick t the old bank contains exactly the rays with `2^j < t`.
The selected index i is just the number of marked rays passed.
Count modulo three. No power of two is an argument to the search.

## Executing a command

At the opening of a command, a selected index divisible by three gives a
high. Otherwise a fresh ray means empty and a previously marked ray means
low. A high queues the current appendant. A low queues nothing. Pop the
head, write the queued symbols in order, and rotate the rule table. Start
the next operation on the very row that finishes the preceding one.

Freeze the indicated subset of **old** marks at the start of each wait.
On every subsequent tick compare these same rays with their starting
values. Count a return when they all match. The bank keeps acquiring new
rays in parallel. They cannot change an ongoing wait.

| Operation | Rays to match | Positive returns |
|---|---|---:|
| Pop high | Strictly before the selected ray | 1 |
| Pop low | Strictly before the selected ray | 5 |
| Append low to a live word | All old marks | 4 |
| Append high to a live word | All old marks | 6 |
| Append low to an empty word | All old marks | 2 |
| Append high to an empty word | All old marks | 3 |

[Return](../../../Rule30/QueueDialGlintReturn.lean) proves that matching
the first i marked rays gives an exact first return after `2^i` ticks.
The first disagreement between two rows separated by a positive delay d
is again the ray indexed by the exponent of two in d. This works at every
starting time, including the first tick of a write.

For the proof, let `H = 8ⁿ` and `R = H·8^length(v)` for the current word v.
[Path](../../../Rule30/QueueDialGlintPath.lean) gives the command tick
`X = H·(body(v)+2)`. On a high the selected ray has index 3n+3, so popping
costs 8H. On a low it has index 3n+1, so five returns cost 10H. Each pop
sets the next H to 8H. For a live word at the start of an append,
`R/2 < X ≤ R`. Thus the old bank has period R, including when X = R.
For an empty word X = 2R and its period is 2R. The table adds exactly 4R
or 6R and advances R to 8R. These identities prove the schedule without
using them to time the observer.

## How much the observer does

[Budget](../../../Rule30/QueueDialGlintBudget.lean) bounds a comparison
that stops at the first mismatch. Over T ticks against one snapshot,
the old rays require at most 2T current samples, even with variable
comparison length. Apply this once to the initial reference and separately
to each consecutive wait. The extension scans visit each new site only
once and reach at most depth `M+2T`. Those bounds exclude opening,
capturing a snapshot and the cost of accessing a spatial address.
A single tick can require arbitrarily many observations.

[Snapshot](../../../Rule30/QueueDialGlintSnapshot.lean) proves which
additional samples are needed at the start of a wait. Before the selected
ray the saved values are the reference bits. On the selected ray the
value is its complement. A pop needs no extra samples. For an append to
a low followed by L symbols, only 3L+1 bits beyond the selected ray
remain to capture. For a high followed by L symbols this falls to
`max(0,3L−1)`. For empty it is zero. Equality of the full captured
values for two live words at the same step and length forces equality
of the words. Thus the bank can temporarily hold the whole queue.

## Independent replay

```sh
lake build Rule30.QueueDialGlintResult
python3 -m unittest -v tests.python.queue_dial.test_queue_dial_glint
python3 -m research.queue_dial.glint.queue_dial_glint
```

The observer receives a callback for the current physical row. A separate
tag interpreter checks the answers afterward. The demo also compares every
row with the native runner. With initial `1` the first command is high
at tick 8. The following transcripts use a single rule for `0` or `1`,
and two subsequent empty rules for the other tables.

| First rule | Later readings | Extra snapshot samples | Full rows checked |
|---|---|---:|---:|
| 0 | Low at 48, empty at 128 | 0 | 129 |
| 01 | Low at 432, high at 512, empty at 1024 | 1 | 1,025 |
| 10 | High at 320, low at 384, empty at 1024 | 0 | 1,025 |
| 1 | High at 64, 512 and 4096 | 0 | 4,097 |
