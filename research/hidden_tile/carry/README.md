# Signed carry-save columns for restarting comparisons

One [restarting detector](../restart/README.md) can test an
arbitrary list of arbitrarily long sign words in a linear-size
Rule 30 patch. The event is a nonzero signed total in at least
one word. A one contributes +1 and a zero contributes −1.

There is a cost to this extension. The installer performs carry-save
arithmetic on all fields after the first. It produces a redundant
weighted representation of each signed sum. It makes no equality
decision and leaves every residual column for a physical comparison.
This is a stronger preprocessing assumption than routing literal
input bits. An arbitrary number of arbitrary-length comparisons
with literal packets in every comparison remains open.

## Two encodings

[Carry.detects](../../../Rule30/HiddenTileCarryFront.lean) handles the first
word directly, with two adjacent packets per sign. [Carry.replace](../../../Rule30/HiddenTileCarryFront.lean)
proves that changing a sign there changes only its 16,560-site slot
at any fixed continuation. All later words use the arithmetic below.
For N total input signs, [Carry.spaceHybrid](../../../Rule30/HiddenTileCarryFront.lean)
bounds the finite patch by 114714 + 535552N sites. The empty input
uses one empty comparison.

[Carry.correct](../../../Rule30/HiddenTileCarryCode.lean) also permits applying
the compressor to every field. [Carry.space](../../../Rule30/HiddenTileCarryCode.lean)
bounds this patch by 6064 + 535552N sites.

## What the installer computes

Take a nonempty even word. Two or four signs form one job
with threshold one or two. For a longer word, reserve the first
sign. If the remaining length is three modulo four, insert the
opposite pair 01 after the second sign in the original word. Feed
the second sign and the rest through a [three-input compressor](../../../Rule30/HiddenTileCarry.lean).

~~~text
p = a XOR b XOR c
q = (a AND b) OR (a AND c) OR (b AND c)
sign(a) + sign(b) + sign(c) = sign(p) + 2 sign(q)
~~~

Continue with p and the next two signs. Send each q to a new
word in the next column. The first reserved sign and the last p
form one physical job. The high word always has even length,
at most half the original length. Repeat with that word. For an
odd input use both completions, one with a zero appended and one
with a one appended. Empty words contribute no jobs.

The low pair has value −2, 0 or 2. Twice the high word's value
is divisible by four. A zero total therefore requires a low tie
and a zero high total. A tied physical comparison hands off to
the next job. A mismatch reports at the fixed nine-site detector.
All jobs are installed before launch via the restart inversions.

The gate layout and thresholds depend only on lengths. The digits
are redundant. For example, the two words 000011 and 100001 each
have signed total −2. Their pairs are respectively (00, 01) and
(11, 00). A job checks the actual signs it receives. The ordinary
Rule 30 run determines whether the next column is reached.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_carry '' 000111
python3 -m research hidden_tile_carry '' 000001
python3 -m unittest discover -s tests -p 'test_hidden_tile_carry.py'
~~~

These [replays](hidden_tile_carry.py) begin with an empty direct
comparison. The first pair is 01 in both runs. The second is 01
or 00. Both runs expose their next complete rows at ticks 18323
and 59392. Only the second run reports, first at tick 82036.
