# When repeated Siren flags meet a clock

A [Siren](../siren/README.md) mark writes `0110`. Each returning copy writes
two more. The [retry theorem](../../../Rule30/CompassSirenRetryResult.lean) proves
that **any 455 consecutive flags within one train cover every ordinary
Rule 30 time residue modulo 455** at their first tap readings. This
simultaneously covers periods 5, 7 and 13. It holds for arbitrary
marked cyclic tag systems, finite inputs and residual queue contents.

For any cutoff and any number of dropped copies, a marked computation
produces a later train long enough for this guarantee. An unmarked
computation produces no qualifying low. The observations still require
an authentic queue launch, a growing address and a moving site. Nothing
here routes the result to a fixed cell or keeps a receiver armed.

## Where and when to read

Let P be the installed board's power-of-two strobe spacing, m the compiled
pop count, j = 3m and W the queue. Encode its contents by B(empty) = 0
and B(bw) = 4 + 2b + 8B(w). Let A = P(1+B(initial tape)).
The [clock proof](../../../Rule30/CompassSirenRetryTime.lean) adds the actual
command lengths on one orbit. At a genuine launch at tick s,

    A + s = P × 2^j × (B(W) + 1).

When W starts with a complete aligned flag, B(W) = 2484 + 4096B(rest).
The first positive clearance of ray j+4 occurs 11 × 2^j strobes later.
[The readout proof](../../../Rule30/CompassSirenRetrySweep.lean) gives a low at
the single physical cell x = tap(j+4) + t at ordinary tick t, with

    A + t = P × 2^j × (B(W) + 12).

A bare low is common. The event includes the certified launch, phase,
head contact and first clearance. This is an exact sender-side test.

## Why 455

One flag consumes four bits, so the address advances by 12. Both the
factor on the address and the positional weight of one complete flag
are 4096, congruent to 1 modulo 455. After k flags, the tape contains
N−k flags, the old residual tape U, and 2k new flags. Its weight modulo
455 is therefore B(U) + 2484(N+k). Every successive reading advances
by the same residue P × 2^j × 2484. This has an inverse since 455 is
odd and 209 × 2484 is congruent to 1. The [arithmetic proof](../../../Rule30/CompassSirenRetryPhase.lean)
constructs the copy index directly.

## A clock that misses forever

This guarantee does **not** cover period 11. On the one-phase marked
input `1`, visit 4n holds exactly n flags for n ≥ 1. The first-clearance
times hit only residues 3, 4, 8 and 10 modulo 11. To check all later
copies, note that 4096 is 4 modulo 11, 4 has order five, and
1 + 4 + 4² + 4³ + 4⁴ is zero modulo 11. Adding five flags changes
neither the weight nor the address factor modulo 11. A receiver that
listens only at residue 0 would miss every first clearance.

Run `python -m research compass_siren_retry --skip 300 --phase 13` to compute
the exact dates with arbitrary-precision integers. The script starts
with 755 flags, discards 300 and finds phase 13 at compiled visit 4904.
It calculates dates from the verified law. The [tests](../../../tests/python/compass/test_compass_siren_retry.py)
also compare with the literal cyclic tag transitions and an independent
next-multiple calculation. The Rule 30 cones rapidly become far too
large for direct simulation.
