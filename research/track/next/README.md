# Read the head on the opening sweep

[Next](../../../Rule30/TrackNextResult.lean) changes how the stationary external
receiver reads a command. An interruption of the raw `11` sweep now
triggers one more sample on that same sweep. Comparing that bit with an
earlier reading gives the current head. The full program can use this
decision immediately when the command opens. A later Rule 30 collision
on the *same ray* still produces the literal head.

This removes the moving count modulo three in [Stripe](../stripe/README.md).
It costs one learned polarity per used mark. **It remains an external
observer.** Sweep control, stored reference bits, packet selection,
division, timers and the final report all still use auxiliary state.
The physical start and the eventual external halt are different events.

## What the observer does

Use exactly Stripe's finite input, its moving sweep and its physical
start at the first missing high at lab site zero. Each moving offset
has one of four external states. It can be empty, marked without a
reference, or marked with reference zero or one. Initially all are empty.

1. At the first low, mark that offset if empty and send a fresh packet.
2. On a low at an existing mark, continue west to the next marked
   offset, regardless of intervening raw bits. There always is one.
3. If that next mark has no reference yet, write its current raw bit
   into the latch. Send high if the current bit equals the stored bit
   and low otherwise. Such packets have their fresh flag clear.

All packets still reach the original left endpoint at generation 2a
for launch age a. Each carries one of three possible messages.
The reference is written just once. Its position and value come
from the orbit, without a calibration table or rank supplied on input.

## Why this works

Let Dⱼ be the first interruption offset at age F = 2ʲ. All ages whose
largest power-of-two divisor is F interrupt at Dⱼ. The offsets
strictly increase.

* At F the offset Dⱼ is new.
* At 2F the offset D₍ⱼ₊₁₎ is new.
* At 3F the interruption at Dⱼ extends to D₍ⱼ₊₁₎ for the first time.
  This supplies its permanent reference.
* Each subsequent extension to D₍ⱼ₊₁₎ occurs another 2F ticks later.

The [phase proof](../../../Rule30/TrackNextPhase.lean) shows that a 2F shift
in both time and space flips the actual bit on that deeper ray. This
holds at every common sampling delay. The launch age of a live queue
with head b and remainder v is

```
A = 3F + 2F × (1 + b + 4 × body(v)).
```

Thus [equality with the reference](../../../Rule30/TrackNextDecode.lean)
is exactly b. Reference acquisition finishes by generation A.
The command receiver uses this flag on the opening packet and
counts one or three subsequent arrivals on its current line.
Only the count advances on the first later arrival. The permanent
dividers and write timer are unchanged.

The [vertical variant](../../../Rule30/TrackNextVertical.lean) also follows
directly. Record the column of the first low at Dⱼ. Wait for the
D₍ⱼ₊₁₎ mark to cross that very column, a positive number of ticks later.
The same test works if both the reference and current sample are
taken this way. Each sweep stays in its own interruption column
for the second reading. The column can differ between sweeps.
This variant is a separate observation identity. The timed packet
channel uses the continued westward sweep.

## Causal connection to both later collisions

At command k, F = 8ᵏ. Let the early sample be at generation t, site x.
The [path theorem](../../../Rule30/TrackNextPath.lean) gives the literal head
at (t+F, x+F) and its complement at (t+3F, x+3F). Changing the bit
at (t, x) and holding its eastern exterior fixed reverses both later
answers, regardless of any other changes to the west. This intervention
is a causal test. The actual run has no edits.

At the receiver, the new decision is available 2F ticks earlier.
It changes neither the selected completion time nor the output time.
Fresh flags also occur on nonhalting computations. Only a fresh
interruption at an actual command boundary means the queue is empty.

For every nonempty tape and every cyclic program, Lean proves eventual
external report iff halting. For every two-counter input to the fixed
interpreter, there is exactly one report time on a halting computation.
Otherwise there is no report and every command has the deeper contact
and correct opening bit. Lean certifies the event protocol. The replay
code is independently tested.

## Replay

```sh
make orbit_fast
python -m research track_next
python -m research track_next --literal --until 500
python -m unittest discover -s tests -p 'test_track_next.py'
lake build Rule30.TrackNextResult
```

Accelerated and scalar runs agree through 66,000 generations for
cyclic rules `0` and `10`. The first generated symbol is command
k = 2, so the two later raw readings follow by 64 and 192 ticks.

| Tape | Early generation, site | Reference | Raw | Head | Receiver reads | Auxiliary reply at zero |
| --- | --- | --- | --- | --- | --- | --- |
| 01 | 2504, 2436 | 1 | 1 | 1 | 4994 | 65598 |
| 11 | 19784, 19714 | 1 | 0 | 0 | 39554 | None through 66000 |
