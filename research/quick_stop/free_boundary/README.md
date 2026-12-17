# How far can one initial bit reach?

At site 3 a clock ticks every eleven steps. For [this receiver](../free/README.md)
we know exactly **what it would take** to extend the
[1,007 available first breaks](../free_span/README.md) to arbitrary
delays. The equivalence below is proved. Whether any of its three
conditions holds remains open.

* Every date 32 + 11k is possible with a finite eastern input on the
  same pair of periodic backgrounds.
* There is a permanently ticking initial row for which **no finite
  eastern prefix can guarantee continued ticking**. After any finite
  prefix there is a finite input that preserves the prefix and causes
  a break.
* For every distance there are two initial rows differing in just one
  cell beyond that distance. One has a permanently ticking column.
  The other shows the report `11101` there.

In all three questions the clock and the first twenty cells to the
east of zero are fixed. In the last two we allow arbitrary infinite
eastern data when describing the limiting row or the single-cell
pair. The proof converts successes back to finite inputs. It does
not require a computable limit. The first condition only asks for
one finite input per date.

[Chord](../chord/README.md) already gives a single-cell example
at site 2,522. Its two inputs both have blank right tails.
The fact that a clock can run forever on its own is much weaker.
For example the neutral seed already forces permanent ticking from
a short prefix. No initial change far enough east can affect it.

## Why the three tests agree

1. If arbitrarily late reports occur, at least one value of site
   21 still allows arbitrarily late reports. Fix such a value, then
   continue one bit at a time. A report on the resulting limit
   would be determined by a finite light cone. That would forbid
   arbitrarily late first reports through this prefix. So the
   limit stays quiet. Each prefix still admits a finite positive
   input because the first warning has a finite past.
2. Keep a long prefix of that quiet row. Replace cells east of
   the prefix one by one by the bits of a successful input through
   its warning cone. At the end a break is certain. Somewhere in
   this finite sequence one replacement changes the answer to
   “does this row ever report?” The two rows on that edge are the
   claimed pair. Each replacement defines a new initial condition.
3. Agreement through a distant cell postpones the first possible
   warning by locality. Thus a remote pair forces a late first break.
   Restarting the receiver after misses and cutting the input to
   the warning cone gives every shorter date.

[Tree](../../../Rule30/QuickStopFreeSpanTree.lean) and
[Limit](../../../Rule30/QuickStopFreeSpanLimit.lean) construct the path.
[Shift](../../../Rule30/QuickStopFreeSpanShift.lean) proves that after every
whole waiting cycle the limit still has the same sensitivity. It can
never enter the known neutral set. [Bit](../../../Rule30/QuickStopFreeSpanBit.lean)
and [Distance](../../../Rule30/QuickStopFreeSpanDistance.lean) prove the last
two steps and the converse bound.

If any trial index k is impossible, all reports occur before
32 + 11k. The first 11k+5 adjustable bits then determine the
entire report history, even with an arbitrary eastern continuation.
A uniform bound would rule out this particular clock with that
fixed entrance as a detector of undecidable halting. Unbounded
delays alone would still leave the problem of attaching a running
tag computation to it.

## An equivalent test using only finite inputs

For every distance, can we find **one date** when a single cell
beyond that distance decides whether the report occurs on that
tick? It suffices to test pairs of words of length 11k+5 for
tick 32+11k. The answers on both sides must hold for every choice
of the remaining eastern tail. Silence at the chosen date still
allows a report on another date.

[finite_iff](../../../Rule30/QuickStopFreeSpanFinite.lean) proves this is
also equivalent to unlimited delay. At each date the light cone
gives a finite Boolean function. If two initial words disagree
on the answer, changing their differing bits one at a time must
cross an edge with different answers. Theorem `concrete` checks
the case of site 2,522 and tick 11,098.

```sh
lake build Rule30.QuickStopFreeSpanFinite
```
