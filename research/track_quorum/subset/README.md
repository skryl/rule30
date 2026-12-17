# Compressing the retained history on legal Fixed inputs

[Subset.fixedCM and openingCM](../../../Rule30/TrackQuorumSubsetDetector.lean)
use one raw reading at site zero per tick on the ordinary
[Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) encoding of a CM2
program with entry label zero. The report is unique when present,
coincides with the genuine empty Queue opening and occurs exactly
when the source terminates.

At tick T put `r = 1 + floor(log₂ T)`, taking the logarithm of zero
as zero. **At most 1 + r³ different retained states suffice**, even
as the two-counter program and both initial counters vary. This is
O(log log T) bits of persistent information. For each fixed input,
the register also becomes permanently constant at a finite date
depending only on its encoded input.

The absolute tick is supplied externally. The transition and output
can reconstruct a complete column by expensive external Rule 30
replays. The bound excludes the clock, scratch space, time and
program size. The proof gives no small implementation of that
external computation. The number of retained states is unbounded
over time and inputs. These limitations explain why the construction
can coexist with the [finite-state obstruction](../checkpoint/README.md).

## What is saved

Write `d` for the integer encoding the source table and `x,y` for the
initial counters. At entry zero the universal interpreter starts with

```
7^d · 11^x · 13^y
```

in its first counter. A candidate key consists of the three exponents.
A special empty state stands for the [common limiting column](../../../Rule30/TrackQuorumDFALimit.lean).
The [shared-prefix bound](../../../Rule30/TrackQuorumCM.lean) implies that if
an actual sample at t differs from this limit then all three exponents
are strictly below `radius(t+1)`. The limit is only a receiver-side
reference. Every queried bit of it has a finite definition using the
corresponding finite light cone.

1. Keep the current key while it predicts the incoming bit correctly.
2. On a mismatch, search successively larger cubes of keys up to the
   permitted radius. Require the candidate to reproduce the entire
   previous history, generated from the old state, and the newest raw
   bit. The actual key lies in range. Choose the first match.
3. The [stream invariant](../../../Rule30/TrackQuorumSubsetStream.lean) proves
   the state still represents the entire measured prefix exactly.
   In fact the cube side needed never exceeds
   `1 + max(d,x,y)`. The bound is independent of the source runtime.
4. [Subset.fixed](../../../Rule30/TrackQuorumSubsetFreeze.lean) proves that at
   or before tick `1 − tap(3|w|+2)` the retained key generates the
   actual Queue word `w` and never changes again. This uses the
   [exact stationary identification date](../dense/README.md).
   The receiver does not need to know this bound.

The output reconstructs earlier samples from the current key and uses
the fresh observed bit in the [Bank detector](../bank/README.md).
[guard and prior](../../../Rule30/TrackQuorumSubsetDetector.lean) distinguish
two facts. Flipping just the reporting bit rejects the report on
the damaged stream. On a legal input the report is already predictable
from the earlier observations and the tick. The same state can recover
the neighboring site 1 on the stated input family. The
[robust recovery lower bound](../cost/README.md) assumes correctness
on every finite western edit, which this compressed construction does
not require.

```sh
lake build Rule30.TrackQuorumSubsetDetector
```

The construction and bounds are proved symbolically. The universal
header is too large for a literal full replay.
