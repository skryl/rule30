# Why one homogeneous Courier control cannot serve both Penta answers

[Simultaneous ports](../../../Rule30/DoubleRelayBobbinTrackPostPure.lean) ·
[Finite strips](../../../Rule30/DoubleRelayBobbinTrackPostPureBand.lean) ·
[Limit](../../../Rule30/DoubleRelayBobbinTrackPostPureLimit.lean) ·
[Penta](../../../Rule30/DoubleRelayBobbinTrackPostPurePenta.lean) ·
[Rolling test](../../../Rule30/DoubleRelayBobbinTrackPostPureRolling.lean) ·
[Finite menus](../../../Rule30/DoubleRelayBobbinTrackPostPureMenu.lean)

Suppose we remove the terminal marker station from the
[repeated dispatch](../post_resume/README.md)
and ask only for the bit crossing site 164. The same Courier
control covers the entire flight, including the last hop.
Can two different inputs send opposite bits indefinitely, each
on its own row with an eventually periodic western side?

**At most one bit can be sent on arbitrarily deep flights of this
form**, even if the two inputs have different western periods,
different calendars and different hop counts. This obstruction
needs no switch to a terminal control and no alarm samples.

## Scope

For a fixed choice n of Courier padding let P = 64360 + 187560n.
The departure is at tick t, from a five-site window beginning at
160+k. Require only the finite strip of (P+1)k sites immediately
west of this window to agree with the control. An ordinary port
has word 0110b. For n=0 the first hop may instead have the masked
port 01u0b, sending u AND b. The natural receipt at site 164 is
at t+Pk, for k>0. The theorem `Pure.receipt` proves this directly
on the finite strip. Arbitrarily deep means that t and Pk−t can
both exceed any prescribed bound.

The hypothesis concerns the actual control pattern on the strip,
not the method used to obtain it. In particular, computing some of
it from an advancing front still meets the obstruction if the full
pattern is the same. It leaves open different channels, a shorter
sufficient control, a nonuniform choice of carriers, or flights close
enough to light speed that Pk−t remains bounded.

## Proof

* If the initial row is periodic far enough west with period p,
  the row at time t remains p-periodic to the left of the disturbance
  cone. The Courier control itself has an ultimately periodic western
  end, of some period q. For a sufficiently deep flight the two
  exteriors agree for at least pq consecutive sites. This extends
  their agreement indefinitely west, by
  [Seam.extend](../../../Rule30/DoubleRelayBobbinTrackPostSeamPeriod.lean).
* The earlier courier can therefore continue through arbitrarily
  many hops. Among arbitrarily late deep departures, two have the
  same time residue modulo P and the second starts more than four
  cells farther east. At the later departure the first packet is
  still present, inside the second control. This forces the control
  to be spatially periodic right up to the port boundary. The old
  bit is the value at offset four of that periodic continuation.
* Two possible periods force the same bit. Translate offset four
  west by both periods, in either order. Both computations give
  the same cell. Hence all such sources, even on different rows,
  must agree on the bit that they can send arbitrarily deeply.

## Concrete consequences

`Pure.example3` uses Dudenhefner's three-instruction CM2 example
with X initially zero or one. On the [Penta clock](../../penta/tempo/README.md)
the former never reports high and the latter eventually always
does. Even cofinal subsets of those reports cannot both be supplied
by such flights. `Pure.changing` allows a common bounded menu of
hop designs, changing the design from round to round.

`Pure.no_replacement` treats the actual Resume calendar. The
rotating forty-class test of a halting instance requires both bits
arbitrarily late on just one row. Its arrival geometry is deep
enough for the same contradiction. These statements concern the
specified Courier family. They leave the general fixed-site
universality question open.

The Lean root is `Rule30.DoubleRelayBobbinTrackPostPureMenu`.
