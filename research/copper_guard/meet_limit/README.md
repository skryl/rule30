# A sharp limit on simultaneous generated commands

The [pair at tick 444](../meet/README.md) has two distinct inputs.
There can never be a third under the following conditions.

* Use the Binary Queue with the same physical strobe length.
* Each execution is at a real command boundary, after consuming its
  entire initial tape. Empty tapes at the boundary are allowed.
* Its physical head tap is at the same site R and tick T.
* The initial rows agree strictly east of R − T. The rest of the
  initial rows, including R − T, can be arbitrary.

The [common rank lemma](../../../Rule30/CopperGuardMeetRank.lean) derives equal
command indices from the shared upper rays. If an upper suffix returns
after a given time while the next bit changes, that fact is independent
of the starting value of the bit. Thus the tap belongs to the same
rank on both sides. The common physical tick gives a common elapsed
strobe count.

Write k for the resulting command index. If the shorter input is u,
the longer one must be **u followed by 1 and then zeros to length k**.
In particular no two distinct inputs of equal length can do this.
Only the first fully generated command on the longer branch can
participate. These conclusions still hold without the shared rays
if equal command indices and equal elapsed strobe counts are given.

For Binary body B, the launch age is 2^k (2 B + 5). If A and C are
the generated tapes from u and v, respectively, equal elapsed times
require

```
B(v) − B(u) = 2^k (B(C) − B(A)).
```

Bodies of length m fill the interval from 2^m − 1 through 2^(m+1) − 2.
Both input lengths are at most k. The only strictly positive possible
left side is 2^k. The [body calculation](../../../Rule30/CopperGuardMeetGap.lean)
identifies the longer input and proves that B(C) = B(A) + 1.
The pair 1 and 110 realizes this exception with k = 3.

For the original three-level Queue the [stronger result](../../../Rule30/CopperGuardMeetLimit.lean)
requires only equal elapsed strobe counts after both initial words
have been consumed. Even the command indices can initially differ.
Each symbol contributes an even base-eight digit. At the smaller
command index the longer word's higher digits therefore contribute
an even multiple of the alignment scale. A strictly later command
would require an odd multiple. Equal indices then force equal inputs.

These are limits on one simultaneous readout. They leave open
input-dependent launch times, other encodings and receivers that
stay ready for commands of unknown index.
