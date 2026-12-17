# A Flare Pin can appear only once

[GuardPin.unique](../../../Rule30/CopperGuardPinChorus.lean) proves that on an
arbitrary Rule 30 orbit there is **at most one space-time point** with
the full [Pin](../../flare/pin/README.md) interface. The result covers high and
low inputs, arbitrary eastern continuations, and all possible later
contact sites and dates. A second low installation is impossible too.

As a consequence, [Chorus](../../penta/chorus/README.md) installations with unequal
public deadlines are necessarily different initial rows. This holds
even across different programs and inputs. In particular,
`GuardPin.consecutive` covers adjacent universal report slots with any
nondecreasing retry numbers. A recurring gate must change the interface.
This result leaves other Flare entrances and alarm criteria open.

## How much support is enough

A contact at site A takes its raw bit from A. It needs the nine
preceding bits `011011110`, in increasing site order, and Flare phase
83 at A−9 for the background farther west. Write `Strip x s A` for
those same requirements on just the interval `[s,A)`, with
`s ≤ A−9`. The bit at A is unrestricted.

Suppose the first contact has the full western support. For any
positive elapsed time t and **any** proposed next site B, the following
western reaches of a second strip are impossible.

| First input | Excluded starts s for a second strip |
| --- | --- |
| Low | s ≤ A − 16 |
| High | s ≤ A − 19 − floor(max(t − 16, 0)/2) |

Even the first support can be finite. If it begins at r, the same
exclusions hold as long as `r+t` is at most both the displayed limit
and `B−9`. [GuardPin.finite](../../../Rule30/CopperGuardPinOnce.lean) fills the
unknown west temporarily in the proof and uses the light cone to
transfer every relevant cell. The actual trajectory runs unedited.

## Finite checks and the infinite bound

The inherited [Pin masks](../../../Rule30/FlarePin.lean) track the first few
ticks against every possible eastern extension. Low enters a stationary
shield at tick 8. High enters a moving wave at tick 16. In every case
the known region consists of a periodic background strictly west of
a boundary and a set of possible words at the boundary.

[GuardPin.pure](../../../Rule30/CopperGuardPin.lean) excludes the nine-bit
template entirely inside pure background. The two remaining cases
are [finite tests](../../../Rule30/CopperGuardPinTest.lean).

* When the proposed template starts east of the known word, one of
  143 background phases must fit the word and the known western bits.
* When it crosses the word, the offset fits a finite range. A bit mask
  includes every completion of the overlapping prefix, allowing all
  unknown bits east of the strip.

Lean checks these exclusions for every initial transient mask and all
[eleven shield phases](../../../Rule30/CopperGuardPinLow.lean) or
[twenty-six wave phases](../../../Rule30/CopperGuardPinHigh.lean).
The shield and wave invariants transport the result through arbitrarily
many ordinary ticks. No finite simulation cutoff is used.
