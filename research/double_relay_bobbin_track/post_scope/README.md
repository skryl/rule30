# A one-column listener and the exact first disrupted tick

[Origin.Script.listens](../../../Rule30/DoubleRelayBobbinTrackPostOriginSignal.lean)
uses one fixed decidable predicate on a nonempty prefix of one stationary
column. Give it the bits at site 0, starting at tick 0. On the aligned
[Resume](../post_resume/README.md) installation of any
two-counter program and input, it accepts arbitrarily late prefixes iff
the program halts. Every acceptance corresponds to a particular positive
physical receipt, with an explicit delay. It needs no separate input
word, rank, appointment time or clock scale.

**This is an external computation on a growing history.** The west is
still prepared without a finite bound. The observer reconstructs the
input and can recover the entire current queue. The theorem does not
give a fixed window, a finite-state detector or a physical wire from
the observer back into Rule 30. Tick numbers refer to the data needed,
with no bound on the time taken to analyze those data.

## What remains valid before a later flight

Compare finite board n with the full installation. Let s be the launch
date of flight n+1 and r its source rank. Search the two **finite**
initial boards n and n+1 at sites −884−i for i from 0 through
s+145,760. Call the first mismatch C. The search always succeeds by
the [four-reading drift test](../../../Rule30/DoubleRelayBobbinTrackPostClashRead.lean).
[Front.successor and frontier](../../../Rule30/DoubleRelayBobbinTrackPostCut.lean)
show that this site is the rightmost difference against every later
finite board and the full installation.

* At site −884+d for every d ≥ 0 the first differing tick is exactly
  C+d. Left permutivity moves that difference one site right each tick.
  Both sites 0 and 164 have diverged before the next receipt. Later
  equality at isolated ticks remains possible.
* [Front.window](../../../Rule30/DoubleRelayBobbinTrackPostWindow.lean)
  classifies every marker start at the old receiver from its landing
  through C−3,286 inclusive. On a positive receipt the only matches
  are 36,181+68,144k ticks after landing. A negative receipt is quiet
  throughout this interval. We have 3r < C+921 and C exceeds three
  times the original record's stop plus 2,000 ticks. No conclusion
  about marker starts in the unprotected gap is needed.
* [Front.sensitivity](../../../Rule30/DoubleRelayBobbinTrackPostWindowEdit.lean)
  includes either one-site intervention, changing the permit or the
  actual head. The same edit in both experiments preserves the exact
  frontier. The next flight supplies a new protected window.
* [Front.interim](../../../Rule30/DoubleRelayBobbinTrackPostReach.lean) gives
  all moving appointments through rank r inclusive, even those between
  dispatches. Their dates, sites and every site on or east of their
  tapped rays agree on board n and the full orbit. The receiver can
  already differ far to their west.

## Recovering the clock at the receipt site

First suppose that the literal input and table are known. At site 164
the eastern continuation from 165 is then known. Each additional tick
of that one column reveals exactly one more initial bit to the west.
For any site d and known east the n-bit strip ending at d and the first
n readings at d determine one another. Every n-bit trace occurs on an
unconstrained west. [Scope.produced and determines](../../../Rule30/DoubleRelayBobbinTrackPostStrip.lean)
prove both statements. A practical implementation drives the known
east with the observed column and applies the inverse equation

```
x(j−1,t) = x(j,t+1) XOR (x(j,t) OR x(j+1,t))
```

to adjacent columns. This uses quadratic bit operations and linear
space for n samples. The lossless correspondence applies to arbitrary
strips. It gives no general lower bound on compressing just the halt
answer on the restricted family.

For command i write R = 164 − tap(3i+1). The [bounded search](../../../Rule30/DoubleRelayBobbinTrackPostLocate.lean)
on n readings returns min(R,n). It scans the recovered suffix for
the rightmost difference from the moving frame after P·2^(3i+1)
steps, with P the clock period. The bit at the tap, needed for the
delay, is available with R+1 samples. R ≥ 127+3i and R+20,002 is no
later than the command. The [generic Reader forecast](../../../Rule30/DoubleRelayBobbinTrackPostForecast.lean)
then reconstructs the timing registers from previous physical reads.
The public scale, rank, recovered date and site even suffice to
[recover the entire queue](../../../Rule30/DoubleRelayBobbinTrackPostReaderReconstruct.lean).
In particular this algorithm carries queue-equivalent information.
The queue can be short while R grows without bound.

[Scope.predicted](../../../Rule30/DoubleRelayBobbinTrackPostListen.lean)
computes each selected receipt from the recovered source appointment
(T,A) as T+64,360(A−164). [Scope.before and exact](../../../Rule30/DoubleRelayBobbinTrackPostSignal.lean)
show that the decision to listen at tick t uses only readings before t.
The additional bit at t is the actual raw receipt. Full moving-frame
computations and the universal rank calendar can be enormous.

## Removing the input argument

For an input word w of length m let L be the original site's coordinate
of the rightmost 1, the final delimiter of the literal header. Its
coordinate is 39 plus the length of the tag in the
[origin encoding](../../../Rule30/TrackOriginHeader.lean). It depends on the
fixed table and m. Set D=L+m. Translate the whole row so the old
site 164+D is now the origin. The right half-line is blank.

[Origin.high](../../../Rule30/DoubleRelayBobbinTrackPostOrigin.lean) proves the
first 1 at zero occurs exactly at tick 164+m. The placement therefore
transmits the length. At tick t ≥ D+164,
[Origin.identified](../../../Rule30/DoubleRelayBobbinTrackPostOriginRead.lean)
recovers w and every original site-164 sample through t−D. No receipt
is earlier than this startup permits. For every t, including startup,
`Origin.prefix_point` says the prefix ending at t accepts exactly if a
positive receipt occurred at t−D. The fixed Script test can therefore
be given just a raw prefix with the stated origin convention.

## Small independent checks

```sh
lake build Rule30.DoubleRelayBobbinTrackPostWindowEdit Rule30.DoubleRelayBobbinTrackPostOriginSignal
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_scope.py
python3 -m research double_relay_bobbin_track_post_scope
```

The Python checks exhaust short column inversions, compare first
differences against direct Rule 30 evolution and recover actual literal
inputs on test strips with a finite west. A separate common-west
two-rule miniature recovers four moving appointments and queues from
161 samples at site 164. For input 11 the fourth contact is at tick
50,749,440, site 50,749,444 with queue 00110. A checked moving-band
period permits skipping long delays. These small checks exercise the
parts separately. They do not expand the universal western installation
or execute its enormous calendar.
