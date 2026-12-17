# One reference pair for a range of generated taps

[Dial Train](../train/README.md) uses a separate physical preparation for
each prefix. One pair of reference rows now covers **every binary prefix up
to an arbitrary finite width**. Both periodic backgrounds, the support
interval, the contact station and the three-sample alarm are common to
the whole range. Each prefix gives a different genuine positive launch
date and a different first alarm date. The detector samples site zero at
every ordinary Rule 30 tick from initialization, including between
launches. It needs no clock.

There is still one reserved physical opportunity per reference pair. The
input selects a time shift and the final raw symbol selects the branch.
This construction therefore does not solve unknown-time detection for
general cyclic tag systems.

## Input and output

Use the cyclic table `(10, ε)` with a mark on reading a one in the second
slot. Encode each free bit `b` as `b0`. Finish with `1` or `10`.
For a prefix of length `n` and weight `r`, both inputs actually append
`10` exactly `r+1` times before step `K = 2n+1`. All earlier mark tests
miss. The short input now reads the generated one in the marked slot
and eventually empties. The long input still has a zero in front,
regenerates the train forever and stays silent. At the short launch
date the long input admits a raw zero parse. Its genuine launch at
step `K` lies later.

The vertical word `000` at site zero occurs exactly for the short
input. It agrees with queue exhaustion, ever reading a marked one, and
the existing Binary observer on this family. Clearing just the generated
tap at that launch on a diagnostic copy erases the marked parse and
restores the entire long-branch future. Every actual run evolves without
interventions.

## Sharing the preparation

Choose a bound `N ≥ 289`. Put `a(r) = 2 body((10)^(r+1)) + 5`, using
Binary's bijective base-two word value. The odd factors start with
13, 45, 173 and increase by the recurrence `a(r+1) = 4a(r) − 7`.
Choose an odd positive common multiple `B` of the factors in use.
The product for weights zero through N covers all prefixes. For
a fixed weight just its own factor suffices.

* Prepare the two reference rows once at rank `2N+2` and date
  `M = 26 · 2^(2N+1) · B`.
* For either input in a pair the strobe period is
  `P = 26 · 2^(2(N−n)) · (B/a(r))`. For fixed weight the period
  depends on length alone.
* Take the reference row selected by the final input bit at ordinary
  time `U = P · age(0, short input)`. This row is the initial finite
  patch between the common backgrounds. Its western phase is unchanged
  because 13 divides U.
* The contact occurs after `M − U` ticks at site `41(M+7)+6`. The
  positive alarm first ends at tick `130M+935 − U`. The paired
  negative remains silent forever.

In Lean the shifted clock selects taps at a rank offset of `2(N−n)`.
This makes the marked tap at a genuine Binary launch coincide with the
same physical cell in every case. The formula for U uses the original
input and its weight. No per-input inverse preparation is needed.
Still, the choice of strobe absorbs the known form of the generated
word. All positive branches have **identical complete rows** at their
respective contact dates and therefore identical subsequent physical
futures. The same holds separately for the negative branches.

## Verification

[QueueDialShift](../../../Rule30/QueueDialShift.lean) proves the general clock
retiming law. [Range](../../../Rule30/QueueDialRange.lean) gives the common
multiple and timing identities. [Physical](../../../Rule30/QueueDialRangePhysical.lean)
places the patch and identifies the actual tap. [Signal](../../../Rule30/QueueDialRangeSignal.lean)
proves the full trace, launch and diagnostic claims.
[Dates](../../../Rule30/QueueDialRangeDates.lean) proves injectivity of the
contact and first alarm dates. [Result](../../../Rule30/QueueDialRangeResult.lean)
includes the live branch, the raw miss and the shared future.

```sh
lake build Rule30.QueueDialRangeResult
python3 -m research queue_dial_range
python3 -m unittest discover -s tests -p 'test_queue_dial*.py'
```

Python checks the source and date arithmetic, including all 1,023 prefixes
through length nine on the width-289 plan. That plan's reference contact
date alone has 85,385 binary digits. The large physical runs are covered
by the proof. Only local responses and low-rank controls are replayed
numerically in the related Dial tests.
