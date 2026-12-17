# The word 11 on the original eight-rule Twin Queue

[Duet.cm2](../../../Rule30/TrackQuorumDuetResult.lean) gives one position
function x(t), fixed for all two-counter tables and initial states.
On the unshifted, unedited [Twin.Fixed](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean)
encoding, the criterion is exactly

```
Rule 30 reads one at x(t) at time t
and one at x(t+1) at time t+1.
```

A halting instance has such pairs arbitrarily late. A loop has
none. The two bits are consecutive in the raw stream, with no
clock signal, counter, strobe filter or variable-length word in the
recognition predicate. [Duet.twin](../../../Rule30/TrackQuorumDuetResult.lean)
also applies to arbitrary finite two-counter controllers.

**The position function does substantial external work.** It uses
the clock, enumerates hypothetical inputs and deletion words,
computes an arithmetic displacement from their codes and calibrates
a moving tap from the fixed panel. It can jump across the entire
occupied interval in one tick. These features leave the fixed-site
and bounded-speed questions open. The calculation never reads the
installed word, past samples, or a simulated run of the source.
The address calculation itself has access to the discrepancy in
the proposed deletion equation. In particular, this experiment
does not establish that the automaton has independently discovered
a terminal command or emitted its own local halt flag.

## A two-site selector for an ordered input family

Let F(j) be the Twin input with the universal entry instruction,
first counter j and second counter zero. The [fixed interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean)
puts the whole program and its input in j. The slot enumeration
considers *every* natural j, including codes the interpreter may
never produce.

Two geometric properties of the actual compiler make this possible.

1. [Growing](../../../Rule30/TrackQuorumDuetFamily.lean) shows that the words
   lengthen strictly with j. Their low-octal-first Queue body codes
   B(F(j)) also increase. Thus their initial westernmost ones move
   strictly farther west. Each such one continues west at speed
   one, with only blank cells ahead.
2. Each Twin bank begins with 2^j X tokens followed by a Y token.
   Every larger bank still has an X at that Y position. The first
   disagreement is at a fixed rank k(j), independent of how much
   larger the other bank is. [Bank framing](../../../Rule30/TrackQuorumDuetTape.lean)
   uses the high first bit of the payload on the odd junk lane.
   If the first different framed bit has zero-based position m,
   the eightfold Weave expansion and octal Queue digits give
   k(j)=24m+1. [Onset](../../../Rule30/TrackQuorumDuetFamily.lean) identifies
   this rank's tap as the rightmost disagreement. It remains a
   disagreement as the tap moves east at speed one.

For an appointment labeled i, choose a strobe s so that

```
B(F(i))+1+s ≡ 2^k mod 2^(k+1),   k = k(i).
```

At date T=P·s the actual tap at site T+tap(k) is high on i and
low on every j>i. The western edge of F(i) at time T−1 is high
on i and blank on every j<i. Together these tests isolate i.

## The external arithmetic

For each candidate h, let v be the concatenation of appendants
produced by its one symbols, cycling the table at every symbol.
This single pass over h is independent of the actual input. With
w=F(i), form the signed integer

```
d = B(w) + 8^|w| B(v) − B(h).
```

By injectivity this vanishes exactly when h=w followed by v.
[TrackPairRead.stopWord](../../../Rule30/TrackPairReadWord.lean) proves that
existence of such a word is equivalent to cyclic-tag termination.

Let L and R be the hypothetical occupied endpoints for w at
ordinary tick T−1. The first sample site is L+d(R−L+1). A nonzero
displacement places the sample strictly outside the entire possible
support for every j≤i. The eastern tap excludes j>i regardless of
that displacement. [Duet.selector](../../../Rule30/TrackQuorumDuetProbe.lean)
proves that both readings are high precisely for the actual i and
a valid deletion word. This multiplication makes a candidate
comparison part of the external position calculation.

The binary [calendar](../../../Rule30/TrackQuorumDuetDates.lean) uses labels
z=0^padding 1 0^i 1 h with arbitrary nonnegative padding. Think of
mark(z) as z in low-bit-first order with a high terminator. Labels
without both separators cannot pass the deletion test for a
nonempty Twin word. For length m=|z|, use the appointment only
when k+2≤4m. Its strobe is

```
s = mark(z)·2^(4m) + 2^(k+1) − ((B(w)+1) mod 2^(k+1)) + 2^k.
```

The address decoder uses m=floor(log₂(s)/5), then takes the m
bits above the lowest 4m bits. At every other tick the [path](../../../Rule30/TrackQuorumDuetPath.lean)
reads the actual first blank beyond the advancing eastern edge.
Appointments are at least three ticks apart, so every occurrence
of 11 uses exactly the two intended probes.

[Duet.fixed](../../../Rule30/TrackQuorumDuetBound.lean) gives an exact
finite-time bound. An occurrence **finishes before**

```
P · 2^(5(j+n+2)+1)
```

if and only if the installed **cyclic-tag** computation halts
by step n. Here j is the encoded integer, P the fixed panel
period. This is exponential in the deletion count and j. The
unary banks alone have length at least 2^j. The bound is not a
runtime guarantee in original counter-machine steps or in the
bit length of the source input.

## Controls and replay

[Duet.extremes](../../../Rule30/TrackQuorumDuetControl.lean) shows that on
any diagram respecting the eastern causal edge, a recurring match
requires occupied sites near both causal extremes on adjacent rows.
At the first tick t the observed site is at most −t. The second
observed site is at least (t+1)(1−2^−(m+1)). The label length m
grows without bound at late matches. A bounded-width translated
signal cannot do this. In particular [Duet.contrast](../../../Rule30/TrackQuorumDuetControl.lean)
uses the very same initial row, times and addresses. Arbitrarily
late halting pairs on Rule 30 disappear on right shift (rule 240),
identity (204) and left shift (170).

```sh
lake build Rule30.TrackQuorumDuetControl
python3 -m unittest discover -s tests -p 'test_track_quorum_duet.py'
```

The [Python replay](track_quorum_duet.py) uses the illustrative
family F(j)=1^j0 and k(j)=3j+1. This fits the same geometric
hypotheses at small scale. With one empty appendant and installed
word 0 the first pair spans ticks 1,441,951 and 1,441,952, at
sites −1,442,273 and 1,441,937. [Tests](../../../tests/python/track_quorum/test_track_quorum_duet.py)
evolve the required moving strips at every ordinary tick through
the last three-bit label. They also compare reduced eastern
appointments against exact light cones. The full Twin instance
is established by the proof and is much too large for this replay.
