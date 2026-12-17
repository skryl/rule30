# Stationary columns select queue operations by matching traces

[Post](../../../Rule30/TrackPostResult.lean) reads one fixed column per
candidate operation. Every even site at or east of zero gives its
own raw timing signal. The first later column passing a prefix test
selects the pop. To append a word, count a fixed number of later
prefix matches. The count depends only on that word. There is no
division by the current stride or reflection timer in this observer.

**The comparisons and control are external.** This is a sequential
event protocol on the observed space-time diagram. It requires
arbitrarily long vertical prefixes, records of previous comparisons
and visits to different sites. Lean does not prove bounded-speed
delivery of this protocol. [Next](../next/README.md) remains the separate
unit-speed receiver. The halt sample here is a raw observation used
by an external test. No fixed Rule 30 site is known to announce halting.

## Each column supplies its own trigger

Start from the [Stripe input](../stripe/README.md), a finite alternating
interval from −L to zero surrounded by blanks. L is the queue's
octal body, potentially exponential in its length. At each
nonnegative site independently apply this rule.

1. Wait for the first high.
2. Reject this site permanently if the next bit is low.
3. Otherwise take the first subsequent low as the local trigger.

The [arming proof](../../../Rule30/TrackPostArm.lean) shows that every odd
site is rejected. Every even site i triggers once, on generation
a = i+L+2. The controller does not have to know L for that test.
The trigger supplies a candidate, including many candidates that
will never be selected.

Read vertically from the trigger, with offset zero denoting the low
itself. For calculations write V(a) for the entire vertical trace
starting at generation a at site a−L−2. The reference V(0) is one
raw column two positions west of the stripe. It is identical for
all nonempty inputs. During preparation the observer also uses
positive even ages with negative sites, starting at −L. The
right-hand command sites from command one onward are all nonnegative.
The first symbol uses Stripe's two-bit vertical startup at zero.

## First difference and a head bit

For any two even ages differing by an odd multiple of 2ʲ, j ≥ 1,
the [first disagreement](../../../Rule30/TrackPostMatch.lean) between the
two traces is exactly at offset Dⱼ−2. The D values are the
[interruption depths](../../../Rule30/TrackStripeClock.lean) of Stripe, now
[proved independent of the input](../../../Rule30/TrackPostCommon.lean).

At each post record the offset of the first difference with V(0).
At a selected command boundary a previously unseen offset means
the queue is empty. Otherwise take the next larger recorded offset.
The bit at that lag equals the current head after comparison with
one calibration bit. Use the first earlier repeated occurrence of
the current first-difference offset as the calibration post.
The [learning proof](../../../Rule30/TrackPostIssue.lean) requires no rank
table in advance.

## The first matching post is precisely the pop

Let j = 3k for command k, F = 8ᵏ and A be the command's launch age.
Test subsequent posts against V(0) through offset D₍ⱼ₊₁₎−2 inclusive.
For the initial command use offset one. The
[selection theorem](../../../Rule30/TrackPostGate.lean) proves that the first
success occurs at A+F for a high head or A+3F for a low. This excludes
every intervening site. The two possibilities need no reserved locations.

The [two candidate bits](../../../Rule30/TrackPostFork.lean) give complementary
answers at this offset. Comparing the first with the reference gives
the head. Comparing the other gives its complement. Changing the
current post's sample at this same lag and keeping all sites to its
east fixed reverses both later readings. Every earlier observation
at either candidate is unchanged. This follows from the rightmost
difference moving east one position per tick. Actual runs have no edits.

## Writes by counting returns

At the selected pop age C, use the greatest offset that distinguished
a **strictly earlier** positive even post from V(0). Include this
offset in a snapshot of V(C). Each subsequent match of this prefix
counts once. A low head or empty appendant completes immediately.
For a high with appendant w, take the body of w as the required count.

For the proof, let R be the first power of two at or above C.
The [greatest offset](../../../Rule30/TrackPostLimit.lean) corresponds to
R/2, even when C itself is a power of two. Hence the matches are
precisely C+R, C+2R and so on. Counting the required returns gives
[the correct next launch](../../../Rule30/TrackPostWrite.lean). The schedule
uses a variable amount of recorded information even though each
word's return count is fixed.

For every nonempty queue and cyclic table, the event protocol
recognizes exactly halting computations. For every encoded fixed
interpreter input that does not halt it never reports, and every
later command has a distinct stationary site with the correct local
trigger and head sample. The active sites move east between commands
by at least 8ᵏ. Future unknown columns are not labeled in advance.

## Replay

```sh
make orbit_fast
python -m research track_post
python -m research track_post --literal --until 500
python -m unittest discover -s tests -p 'test_track_post.py'
lake build Rule30.TrackPostResult
```

Scalar and accelerated runs agree through 66,000 generations with
rules `0` and `10`. Literal mode independently checks the stationary
trigger at every nonnegative site reached during the run. It uses
quadratic space. The ordinary replay uses narrow moving windows to
collect the same vertical samples.

| Tape | First generated site | Trigger | Head sample | Head | Last sample for external halt test |
| --- | --- | --- | --- | --- | --- |
| 01 | 2442 | 2496 | 2510 | 1 | 32805 |
| 11 | 19720 | 19776 | 19790 | 0 | None through 66000 |
