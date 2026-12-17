# Finding the address by comparing cells

[Sail.fixed](../../../Rule30/PentaSailRun.lean) gives a one-cell observer for
the fixed [five-rule universal tag system](../overview/README.md). Every input uses
the same rule starting at strobe zero. In addition to the fixed program,
that rule gets the current date and a single raw Rule 30 bit. The
reader finds the required address by moving one ray west at a time
until a pair of readings disagrees. It never looks up a tap location.

The initial finite patch still comes from the [Veil loader](../veil/README.md).
That setup uses tap locations. The query schedule and date arithmetic
remain external. Within a search the visits respect the Rule 30 speed
limit. Starting the next search at the eastern edge can exceed it.
This is a moving observation theorem, with no physical halt alarm.

## One search

The strobe is 32 ordinary ticks. To service a [Reed](../reed/README.md)
appointment t, compute its logical rank r using the octal digits of t
and the fixed table. Put H = 2^r. No coordinates depend on a precomputed
sequence of distances. For n = floor(log₂ t), using n = 0 at zero, put

    B = 2^(2n+20)
    stamp(t) = B t + t
    u = stamp(t) + H (4j + a).

Visit site 32u − 2 − j at tick 32u. Begin each search at j = a = 0.

1. At a = 0 read b. Revisit the same ray at a = 1 + 2b.
2. Compare the new reading with the bit encoded by a. Equality
   advances j by one and sets a to zero.
3. On disagreement, use the first bit b in Reed's update and jump
   to the stamp of its next date. If the decoded date tests positive
   for exhaustion, freeze.

[The address proof](../../../Rule30/PentaSailFind.lean) uses a special property
of this panel. All rays east of tap r repeat in H strobes, and tap r
complements after H. Either return delay is an odd multiple of H.
Thus the first mismatch identifies the tap exactly. The first reading
there has the desired value because u at a = 0 differs from t by a
multiple of 2H.

The observer needs no extra storage for j, a, t or the previous bit.
Recover n by taking floor((floor(log₂ u) − 20)/3), clamped at zero.
Then t = floor(u/B) and (u − stamp(t))/H gives 4j + a.
[The bounds](../../../Rule30/PentaSailBounds.lean) give H ≤ 16(t+1) and the
finite initial support gives j ≤ 64H. Consequently
[t + H(4j+a) stays below B](../../../Rule30/PentaSailWindow.lean) throughout.
Every query date increases strictly until exhaustion. On nonhalting
inputs it increases strictly forever.

## Replay

    lake build Rule30.PentaSailRun
    python3 -m research penta_sail
    python3 -m unittest discover -s tests -p 'test_penta_sail.py'

For the table 00,01 on inputs 10 and 01, the first eight Reed
appointments take 422 samples each. Sample 421 in both cases is on
ray −39 at tick 23021437375764445523395855817325149024. It reads a
generated zero on 10 and a generated one on 01. The comparison comes
1,024 strobes later in the first case and 3,072 later in the second.
The first run then reports exhaustion, while the second continues.

The sampler advances exact clipped right-moving suffixes to their first
full return, using equality of every retained bit to reduce large dates.
The replay compares against a separate Reed trace. A further test
disables the distance lookup after installation and checks both runs
directly. The huge ordinary dates were reached by period reduction.
