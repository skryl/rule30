# Why the recurring Post receiver needs an aperiodic west

[Post Resume](../../double_relay_bobbin_track/post_resume/README.md) gets an
unbounded stream of genuine reports on one Rule 30 orbit.
[GuardPost.aperiodic](../../../Rule30/CopperGuardPostResult.lean) proves that
its initial row has **no eventually periodic western tail**, for every
source emitter, including the permanently quiet case. This rules out
using that row as the finite input patch between periodic backgrounds.
It leaves open other ways to transport the same report bits.

The obstruction concerns the physical tape that ends each westbound
journey at a receiver. It is independent of which packets arrive.
Changing permit bits, dropping arbitrarily many appointments, or using
different eastern data cannot rescue that tape at arbitrarily late
appointments.

## A terminal strip must have a defect

A fast Courier launch after `t` ticks has origin `160+k`. The raw
bit is four places to its east. Each hop takes 64,360 ticks and moves
one cell west. The tape to the west of the launch must both carry
the bit for `k` hops and tell it to stop travelling.

* [GuardPost.distinct](../../../Rule30/CopperGuardPost.lean) compares a stationary
  sink with an indefinitely moving courier. At tick 36,669, site −1,044
  relative to the initial origin reads the sink payload. The same site
  and tick on the moving route give equal answers for both payloads.
  The moving route has already cleared the relevant causal cone at
  tick 36,402. Comparing two ordinary runs with matched payload and
  eastern data forces some western support bit to differ within 37,713
  cells of the origin.
* [GuardPost.displaced](../../../Rule30/CopperGuardPostStrip.lean) transports
  that distinction through any number of hops. In local launch
  coordinates the finite trip agrees with the endlessly moving tape
  on `[−64361k, 0)` and differs somewhere in
  `[−64361k − 37713, −64361k)`. The proof uses only the finite
  western strip comprising those two intervals. No assumption on
  the actual payload or permit is needed.

## Why a periodic tail cannot supply the defect

Suppose the initial row has period `p` strictly west of `−a`. By
finite propagation speed, at tick `t` it still has that period strictly
west of `−a−t`. The endlessly moving tape also has an eventually
periodic west, with some onset `c` and period `q`. Take
`M = 37713 p q`, a common period at least as large as the defect interval.

If `64360k ≥ t + a + c + M + 161`, moving any proposed defect east by
`M` reaches the agreement interval while staying inside both periodic
regions. This would force the defect to agree too.
[GuardPost.limited](../../../Rule30/CopperGuardPostBarrier.lean) makes the
result uniform over all rows with that onset and period.

## Applying the bound

[GuardPost.retained and far](../../../Rule30/CopperGuardPostResume.lean) verify
the strip in every actual Resume record. Record `n` has
`64360k ≥ t + n`. Therefore every fixed onset and period eventually
fails, even on the sequence of finite approximations taken one at a
time. [GuardPost.future and different](../../../Rule30/CopperGuardPostFuture.lean)
show that no finite warmup makes the infinite row's western tail
periodic and no two different dates agree on an entire western half-line.

[GuardPost.noSubstitution](../../../Rule30/CopperGuardPostChorus.lean) also
rules out replacing the [Penta Chorus](../../penta/chorus/README.md) gate by this
same terminal strip at the same physical sites and dates. It covers
all retry choices and input sizes. Chorus places the raw report too
far east for this slow courier to use a periodic tail indefinitely.
The theorem does not assume the actual Flare Pin gate uses that strip.

A new receiver could avoid this particular obstruction by dispensing
with the terminal strip or reducing the distance enough that the
required defect stays inside the expanding causal cone. Either route
still needs a repeatable physical interface and an alarm with no
false reports between visits.
