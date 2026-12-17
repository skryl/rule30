# A fixed template for every moving comparison

[Swing](../../../Rule30/QueueDialSwingResult.lean) follows the same physical
Penta orbit and reaches exactly the same two cursor positions and
command dates as [Cursor](../cursor/README.md). **Every spatial
comparison now uses the tick-one template**, including all writes.
No later row has to be retained.

There is a cost. A temporary signed marker moves one unit per tick
during parts of each append. Its position can encode the entire
queue during a write. The marker is an external counter and never
changes a Rule 30 cell. The moving comparisons remain unbounded
and Penta report selection still uses the externally known calendar.
This does not establish a local detector or universality.

## The write procedure

Keep the two-cursor initialization, head decision and deletion.
Replace the append procedure for each bit, including the initial
input, as follows.

1. Start a marker at zero. Move it one step right per tick until
   the first positive template return at the old rear.
2. Move it one step left per tick until the second return. Hold
   its position there.
3. Observe four returns in total. At each one scan west from the
   endpoint until reaching a mismatch with the template. The
   westernmost of these four positions is the next rear.
4. For a high, wait for two more returns at the old rear. Then,
   for either bit, move the marker right one step per tick until
   it is back at zero. Switch to the new rear.

## Why the new rear is observable

Call the old rear period P and the write's starting age since tick
one a. At each genuine write, [the age bound](../../../Rule30/QueueDialSwingCross.lean)
gives 0 < a ≤ 2P. This follows from the current tape encoding and
continues to hold after every bit. The next four template matches
must therefore be one of these lists.

| Starting age | Four return ages in units of P | Westernmost scan |
|---|---|---|
| 0 < a < P | 1, 2, 3, 4 | Fourth |
| P ≤ a < 2P | 2, 3, 4, 5 | Third |
| a = 2P | 3, 4, 5, 6 | Second |

In each case 4P has the largest power of two as a divisor. Its first
mismatch lies [strictly west](../../../Rule30/QueueDialSwingWest.lean) of all
three others. This is the same position that the old saved-row
comparison identified after a delay of 4P. Here it can be found
earlier, solely by looking at the installed template.

## Restoring the correct phase

Let u be the first return delay, between 1 and P. Later returns
are P ticks apart. At the second return the [marker](../../../Rule30/QueueDialSwingMarker.lean)
is at u−P. After the fourth or sixth return, walking back to zero
takes P−u ticks, possibly zero. Total duration is exactly 4P for
a low and 6P for a high. The observer need never compute P.

For 0 < a < P, the temporary marker position is exactly −a.
[Swing.stored](../../../Rule30/QueueDialSwingPath.lean) proves this limitation.
Once the append finishes, the marker returns to zero and the
ordinary two-cursor protocol continues. At the designated Penta
indices there is a high if and only if the source terminates.
Any cofinal selection of reports still suffices.

## Independent checks

```sh
lake build Rule30.QueueDialSwingResult
python3 -m research queue_dial_swing
python3 -m unittest discover -s tests -p test_queue_dial_swing.py
```

The replay checks the fixed-template observer against the earlier
snapshot protocol and the native orbit at every tick. On input
`10` with sole appendant `1`, the two initial writes and the first
generated write find the new rear on crossings two, three and four
respectively. The generated write holds the marker at −1,536.
