# Anchor

Both inverse preparations of the [Toll](FORWARD_LOOM_TOLL.md)
alarm can be made with **fixed durations and fixed cuts for the
whole raw length**. The new encoder produces the identical
finite patch, cell for cell. The candidate date appears only
in the correctness proof. In particular the construction never
subtracts the raw launch rank from the target rank.

For depth d let R be the reference Queue rank from
[Sieve](FORWARD_LOOM_SIEVE.md), P the Queue period, T = PR
and H the common transfer tick in Toll. Work in the coordinates
before the final translation to the stationary detector.

1. The flag selects one of two fixed phases of the same Queue
   origin. At tick T prescribe the equal-width route field below
   the incoming ray. Each route is a literal copy or a constant.
   Reconstruct the lower half of the initial row with T inverse
   steps. The target uses a dummy zero extension at the incoming
   site and above.
2. Advance this row in the moving frame by P ordinary ticks.
   Read raw tape positions in order with the last token fixed to E.
   For position i select the advance by 4P·8^i for zero, or by
   6P·8^i for one. These are the usual Queue initialization shifts.
   Only this forward initialization varies with the literals.
3. At tick H prescribe the pair-comparison field and receiver
   below the transfer site. These also use literal copies and
   a dummy zero extension. Reconstruct the lower part with H
   inverse steps. Translate to the stationary origin and retain
   the same finite patch bounds as Toll.

The inverse solvers use the actual incoming history up to their
fixed cuts. In step 3 this history can include the contact. No
population, equality test, generated configuration, or candidate
date is sought by either solver. No preparation occurs after the
row is installed.

## Why the construction agrees

The shifts total Pe, where e is the ordinary launch rank with
the flag fixed to E. At tick T−Pe the first two steps have thus
placed the route field correctly. The higher rays initially agree
with the true Queue clock. If the rows differed between this
field's lower edge and the incoming ray, the rightmost such
difference would still exist on the same moving ray at T−Pe.
This contradicts the field agreement.

The remaining lower portion in the Toll construction already
gives exactly the required comparison panel at H. The same
rightmost-difference argument now proves equality of the entire
initial rows. The argument also certifies that the same one-cell
interventions have the same effects on the two constructions.

## Scope and verification

Import `Rule30.ForwardLoomAnchorResult`. In
`Rule30.ForwardLoom.Anchor`, `code` is the fixed-horizon
constructor, `exactCode` proves equality with Toll on all raw
strings, `works` relates the moving Queue and stationary Rule 30
alarms, and `causal` checks the two independent interventions.
The detector is the five-site word or the period-101 failure at
site zero. The nonregular source, common dates, false marked
parses and permanent silence results of Toll are unchanged.

The inverse durations are huge. This is an exact rearrangement
of a prepared rendezvous. Its western history is computed during
initialization, and the candidate command ordinal and reference
payload remain length-specific. The contact's high value alone
does not decide whether a command was actually reached.
