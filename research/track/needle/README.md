# Following a queue by its moving edge and one cursor

[Lean verifies](../../../Rule30/TrackNeedleResult.lean) an external reader for
every cyclic tag program on a nonempty tape. Each raw tick it receives
one observation, the position of the rightmost departure from `11` in
a moving frame. It compares positions, watches for new records and
moves a signed cursor one step per tick while a write is pending.

For the fixed eight-rule Twin interpreter the reader reports once
iff the encoded two-counter computation halts. This holds for every
program and starting state. On a nonhalting input it never reports.

The reader has **no appointments, saved tape, band snapshot, command
count or time register**. It still stores unbounded marker positions
and the cursor. Finding the edge can require a scan of unbounded
width. Comparisons and cursor turns are performed externally.
An autonomous physical alarm remains open.

## What the reader sees

Use a finite patch with blank tails. Work one cell farther east on
each tick. Starting at the rightmost high, compare the row with
a pair of adjacent highs surrounded by zeros. Look west to the first
mismatch. If the immediate neighbor is low, its position is the answer.
Otherwise take the next high farther west. Denote the reported moving
position by p.

Keep a running minimum starting at zero. An observation strictly below
the old minimum is a record. [The pulse theorem](../../../Rule30/TrackNeedleResult.lean)
derives these records from one running marker. The record stream is
infinite with unbounded gaps, including on nonhalting inputs.

The fixed cyclic program is in the reader's finite control. It can
be large. The input row is prepared using the raw initial tape alone.
No stopping time enters the construction.

## One command

Start with the first position as the front marker. Then repeat.

1. Wait for the first three subsequent observations at or west of
   the marker. Keep the first position and its record flag. On that
   first hit provisionally start the cursor for the current rule.
2. Compare the first and third positions. The head is high exactly
   when the first is farther west. The farther west position is also
   the next front marker.
3. If the head is low or its rule is empty, discard the cursor. Take
   the record flag of the farther west observation. Report and stop
   if it was a record. Otherwise start the next command immediately.
4. For a high head with nonempty rule, let the cursor finish. Start
   the next command at its return. Advance the cyclic rule once per
   command.

These are comparisons of actual edge locations on the same Rule 30
run. The observer never changes a cell. A decision uses only the edge
prefix through the current tick, as proved in
[Causal](../../../Rule30/TrackNeedleCausal.lean).

## How a write times itself

For a rule word v let B be its octal packing with earliest digit first,
4 for a low and 6 for a high. B is even. The reader stores the binary
digits of B/2 in its finite rule table.

The provisional cursor starts at the origin. Move it by +1 each tick
until the first record at or after the start. At that record use the
first digit of B/2, least significant first, to set the direction.
A one means −1 and a zero means +1. At each further record discard
the digit just used and take the next. When all digits are exhausted
keep moving by +1 and accept the first return to zero, including the
instant the last digit is discarded. Earlier crossings are ignored.

The key fact is that record intervals double. If the first record
has absolute age R, the successive intervals have lengths R, 2R, 4R,
and so on. Over a negative interval of length L the cursor loses 2L
against uninterrupted forward motion. Therefore the total delay
is exactly B·R ticks. [Flight](../../../Rule30/TrackNeedleFlight.lean)
proves that the final return exists, occurs at just this time and
cannot precede the head decision. The last comparison is verified
in [Release](../../../Rule30/TrackNeedleRelease.lean).

## Why the right observations recur

The proof uses quantities that the reader never computes. Let k be
the raw command number and n the current tape length. Put

```
F = 8^k
R = 8^(k+n)
A = F · (1 + body(current tape))
```

Start from the adjacent pair at −1 and 0. For the original tape u,
prepare the row at age `1 + body(u)`, translated to the moving frame.
Place at moving position zero the departure seen at the
earlier reference age `8^length(u) / 2`. This translation initializes
the previous record by geometry. Both preparations are finite and
can be extremely expensive.

At absolute age s the departure position is the clock tap of the
lowest set-bit index of s. A higher index is strictly farther west.
Thus new records occur exactly at powers of two. For a nonempty tape
we have R/2 < A < R. The first three hits of the marker threshold
are at A+F, A+2F and A+3F. Looking at the two outer hits gives

| Head | First hit rank | Third hit rank | Age after deletion |
| --- | --- | --- | --- |
| Low | 3k+1 | 3k+3 | A+3F |
| High | 3k+3 | 3k+1 | A+F |

A high head with a nonempty rule starts the provisional cursor at A+F.
The next record, including that instant, is R. The return adds B·R
to A+F, the exact [Queue](../../compass_queue/overview/README.md) append term.

For a high head with empty rule the observer finishes its comparison
2F ticks after the true next launch. Its next threshold is already
known, and the first hit is still 6F ticks ahead. The reader misses
nothing. For either deletion without a write, a record precisely at
the corrected launch means the remaining tape is empty.

## Reproduce

```sh
make orbit_fast
python -m research track_needle
python -m unittest discover -s tests -p 'test_track_needle.py'
lake build Rule30.TrackNeedleResult
```

The raw runner compares scalar and accelerated evolution for the
cyclic rules `0` and `10`. A separate direct simulation checks the
answers. Only edge positions enter the streaming reader.

| Raw input | First generated head decision | First report |
| --- | --- | --- |
| 01 | 1 at tick 2635 | Tick 32715 |
| 11 | 0 at tick 19913 | None through tick 33000 |

The second source cycles. The all-time reader equivalence is proved
in [Reader](../../../Rule30/TrackNeedleReader.lean). The [two-counter
specialization](../../../Rule30/TrackNeedleResult.lean) uses the existing Twin
compiler and the fixed eight-rule table. This construction uses the
ordinary octal Queue timing, separate from the low-field timing of
[Exact](../../watch_head_canal/solo_exact/README.md).
