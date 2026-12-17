# A westward race for every empty Queue visit

At each opening of the unmodified [Queue](../../compass_queue/overview/README.md), launch a
trial on the same orbit. Two pairs of laboratory sites can decide empty
by observing **which cell first changes from zero to one**. Each pair
waits for the first departure from `00`. Two `01` results mean empty.
A `10` at either pair rejects the trial. The location and arming time
come from the [moving reader](../retry/README.md).
The pairs need no duration, sampled head bit, or clock once armed.

The theorem [`West.universal_duel`](../../../Rule30/DoubleRelayBobbinTrackRetryDuel.lean)
uses one fixed eight-rule table for every input two-counter program.
There are arbitrarily late successful trials iff the program halts.
It allows any unbounded set of tested commands, arbitrary finite misses
during each command read, and arbitrary further retries at each address.
No gates or receiver data are added to the initial row.

**The sites stay fixed during each trial. They move between trials.**
The observer still authenticates the opening and selects the origins.
It does not use a predicted halt date. There is no autonomous stationary
detector here.

## One pair sees the race on three actual inputs

Take the one-rule program appending `1` and test its second command,
numbered 1. All inputs begin with zero. Its removal costs 192 ticks in
each run. The reader finishes both passes through this command by tick
18112 on all three inputs.

Arm just sites 48817, 48818 at **any** tick from 48832 to 48836
inclusive. Read them from west to east and wait for their first nonzero
pair. This table gives the exact contacts on initial patches with two
blank exteriors.

| Input | Tape at command 1 | Tick of first departure | Pair |
| --- | --- | ---: | --- |
| `0` | empty | 48844 | 01 |
| `00` | `0` | 48838 | 10 |
| `01` | `1` forever | 48836 | 10 |
| `0`, diagnostic below | empty before edit | 48838 | 10 |

The diagnostic clears one generated high at tick **22208**, site
**22187**. It changes the right-first arrival to a left-first arrival.
The same single edit blocks every later retry from this opening. On the
untouched positive run the observed trace starting at tick 48832 is
twelve copies of `00`, then `01 11 10`.

## Locations, phases and why a live head always blocks

Let n be the command number, j = 3n, P the panel period, D = 2^j and
t the command's nominal opening tick. A retry uses nonnegative integers
r and k. Its physical release time and source site are

    T = t + P D (8 · 2^r · (k+1) − 1)
    S = T + q.source

For the installed Queue panel, q.source = −2. Only the clock and address
choose the two distances D₁ = q.distance(j+1) and D₂ = q.distance(j+2).
At release, the actual orbit has one of three geometries.

| Current head | Geometry immediately west of S |
| --- | --- |
| empty | All cells strictly between S and S − q.distance(j+3+r) are zero. |
| 0 | The first one occurs at S − D₂. |
| 1 | The first one occurs at S − D₁. |

In the moving frame those three launch ages in strobes are respectively
a multiple of 2^(j+3+r), an odd multiple of 2^(j+2), and an odd multiple
of 2^(j+1). The arbitrary remainder cancels from both collision tests.
[West](../../../Rule30/DoubleRelayBobbinTrackRetryWest.lean) proves these identities.

For a pair at S−d−1, S−d the source on the east takes d ticks to reach
the right cell. If the western one is at distance A from S, with
d < A ≤ 2d, the left cell changes first at tick A−d−1 after release.
The proof uses a reversible implication for a pair of dark columns.
If both remain low for u successive ticks, the entire interval from
S−d−u through S−d+u−1 was initially zero. This forces a departure when
the first approaching one enters the cone. It needs no assumptions
on the data beyond that one.

* [Race](../../../Rule30/DoubleRelayBobbinTrackRetryRace.lean) uses a single pair
  when a+d < D₁, D₂ ≤ 2d, a ≤ d and 2d+3 < q.distance(j+3+r),
  where a is the arming delay. The example has D₁ = 17, D₂ = 19, d = 12,
  r = 1, k = 5.
* [Duel](../../../Rule30/DoubleRelayBobbinTrackRetryDuel.lean) handles every spacing.
  Use r ≥ 4, d₁ = ceil(D₁/2), d₂ = ceil(D₂/2) and any a ≤ n.
  The positive case gives `01` at both. The matching obstruction in
  either live case gives `10`. The other pair need not be consulted
  after rejection.
* [Flight](../../../Rule30/DoubleRelayBobbinTrackRetryFlight.lean) gives a timed
  test for arbitrarily large westward distances d, even beyond both
  possible collision sites. Choose r with 2d+3 < q.distance(j+3+r) and
  2d ≥ D₂. The two sites see d copies of `00`, then `01`, `11` and
  a high on the left iff empty. This uses the westbound front proved
  in [Surge](../../coupler/surge/README.md). The first-change race above removes
  this flight timer.

## A causal veto and a diagonal test

The veto site is ray q.tap(j+2), at time t + P D (3 + 8l), with l ≤ k.
Its value on the empty run is one. Flipping it alone produces a difference
whose rightmost site follows that ray forever. At every retry from that
opening the unchanged eastern corridor now ends at a one at distance D₂.
[Veto](../../../Rule30/DoubleRelayBobbinTrackRetryVeto.lean) proves suppression of
the timed flight and the two [Copper knocks](../../../Rule30/CopperGuardKnock.lean).
The race and duel proofs also identify the new first arrival.

At the same veto time an unedited diagonal test needs no calibration.
Follow ray q.tap(j+2) through floor((D₂−1)/2) additional ordinary ticks.
[Diagonal](../../../Rule30/DoubleRelayBobbinTrackRetryDiagonal.lean) proves that
the entire run is high iff empty, and the next tick on empty is low.
A live one can imitate the first high. Its nearer eastern one breaks
the run before the final comparison.

[Launch](../../../Rule30/DoubleRelayBobbinTrackRetryLaunch.lean) transfers the
relations to literal laboratory coordinates. [Radio](../../../Rule30/DoubleRelayBobbinTrackRetryRadio.lean)
uses k greater than the reader's current lag. Every trial and its
diagnostic appointment then follow the completed read window. A failed
attempt leaves the original orbit available for every later attempt.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryDuel
python3 -m research double_relay_bobbin_track_retry_west
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_retry_west.py
```

The [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_retry_west.py) check
all three inputs, a real eight-phase command, the same edit on multiple
later copies, and a comparison of the clipped replay with a full light
cone. The large universal table is handled symbolically by Lean.
