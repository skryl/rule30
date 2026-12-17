# The deep 124/85 contact is unreachable

[The Lean theorem](../../../Rule30/QueueVetoFuseTrackReverseResult.lean) proves
that **no compiled Track input satisfies the full
[deep-contact predicate](../fuse_phase/README.md)**. Both voltage
values are excluded. The local gate and the
[uninterrupted history bound](../fuse_history/README.md) still apply
independently.

## Two inverse bounds

A Flare half intact strictly west of site a at tick t forces an
initial Flare half intact strictly west of some site b with

    3(a − b) ≤ 26t + 79.

This replaces the older margin of 32t. The
[phase certificate](../../../Rule30/QueueVetoFuseTrackReverseField.lean) accounts
for every phase and all four possible trailing input pairs. Applied to
the echo return, it forces the [eastern continuation](../../../Rule30/QueueVetoFuseTrackReverseGuard.lean)
through 70 sites in the proposed deep-contact setup.

With western phase 124 and eastern phase 85, that continuation forces
a particular inverse wave. The [predecessor calculation](../../../Rule30/QueueVetoFuseTrackReverse.lean)
allows every unknown eastern continuation. Both values of the voltage
feed the [same cycle](../../../Rule30/QueueVetoFuseTrackReverseCycle.lean),
which moves 52 physical cells west per six backward ticks.

Suppose the initial Flare half reaches up to the start A of the finite
patch, and the proposed contact is at site s at tick T. The
[wave bound](../../../Rule30/QueueVetoFuseTrackReverseSpeed.lean) requires

    A + T ≤ s + 4
    26T ≤ 3(s − A) + 58.

But s = r + T for the moving tap r. The first inequality requires
A ≤ r + 4, contradicting the stipulated depth r + 11 < A − 31 P E.
This rules out the proposed deep interface. It leaves other phases,
different fronts and other halting mechanisms open.
