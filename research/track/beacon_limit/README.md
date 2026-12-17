# Three sites identify a singleton, and a late reset can fake the whole run

For either compiled eight-rule source, three cells of a single
[Beacon](../beacon/README.md) visit identify **exactly one** of the
[three successive high commands](../../double_relay_bobbin_track/three/README.md)
that precede exhaustion. The same test works for every valid input.
Select any of the three rows in the table below. Let H be the first
empty command and k the current command. The lead time counts raw
cyclic tag commands.

| Date | k mod 8 | Required tape | Three tap ranks relative to 3k |
| --- | ---: | --- | --- |
| H − 30 | 2 | 1000000000 | 7, 14, 31 |
| H − 20 | 4 | 10000000 | 13, 14, 25 |
| H − 10 | 6 | 1000000000 | 7, 14, 31 |

Check the given phase. The first two cells must be high. The third
must equal the reference polarity for its address. This polarity
depends only on k, the chosen row and the clock. At H−10 the third
tap has rank `3H+1`, the same ray as all five terminal observations.
`Stage.exactAt` proves the exact date, and `Stage.fixed` gives the
two-counter halting equivalence. The reader still computes the
times and locations. A provable obstruction below explains why
the origin of this reader matters.

## Why three cells suffice

Each high has at least six trailing zeros before another high or the
end. This remains true inside the long appendant, including between
its bit records. Also, k plus the current tape length is divisible by
four at every visit. The first cell checks that more than two cells
remain at phase 2 or 6, or more than four at phase 4. This guarantees
five occupied positions so that the second cell is the physical head.
The actual empty visit is at phase 0 on compiled halts.

A high already guarantees a prefix of seven bits. The phase forces
at least eight or ten bits, as appropriate. The prefix contributes
615570 to the address before the common bias. Everything beyond it
is scaled by 2²¹. For a requested size of `7+i` the third tap sees
whether the remainder extends beyond i positions. Its reference
uses `615570 + 2^21 * marker(i)`. At exact size the residual i bits
must be zero because at most three remain. This recovers the entire
singleton without reading the size, suffix or payload. See
[Spacing](../../../Rule30/TrackBeaconSpacing.lean),
[Sparse](../../../Rule30/TrackBeaconSparse.lean) and
[Catch](../../../Rule30/TrackBeaconCatch.lean).

## What a late restart can reproduce

Two different failures of unauthenticated recognition can be proved.

1. **Any chosen input's entire eastern movie repeats.** Choose a
   western cutoff b in moving coordinates. For any two Beacon boards
   x and y on the same clock, there are arbitrarily large D with
   `frame x (D+t) i = frame y t i` for all future t and all `i ≥ b`.
   The assertion also holds on the ordinary Queue encoding at any
   fixed table. Each eastern half-line has a return period. Choosing
   the reset relative to that period brings every site into phase,
   and the right-moving frame depends only on sites to the east
   and its own site. See [Echo](../../../Rule30/TrackBeaconEcho.lean).
2. **Entire valid compiled rows occur again.** Start on any compiled
   instance, choose a target program and entry state, and let the
   target's first counter be sufficiently large. The preparation
   age of that valid instance eventually exceeds the present age
   by any prescribed amount. Its exact row and future then occur
   on the original run in moving coordinates. This holds for five
   fixed interpreters, Beacon, both ordinary Queue encodings and
   both [Span](../span/README.md) encodings. The construction uses the
   actual counter compiler, including the universal number encoding.
   See [Extent](../../../Rule30/TrackBeaconExtent.lean) and
   [Whole](../../../Rule30/TrackBeaconWhole.lean).

The first result applies even to a prescribed target and every
finite width. [Copies](../../../Rule30/TrackBeaconCopies.lean) proves that
an arbitrarily late restart on a nonhalting compiler input passes
the initial band test of a particular halting input, reproduces
its launch transcript and fakes all three singleton signals and
the whole five-visit train. [Blind](../../../Rule30/TrackBeaconBlind.lean)
also excludes any finite spatial or temporal word searched **anywhere**
on these fixed encodings. An occurrence copies after a joint
translation by D ticks and D sites.

The second result allows the target first counter to vary, and copies
the whole unbounded row. [Limit](../../../Rule30/TrackBeaconLimit.lean) proves
alternating exact halting and nonhalting restarts on every Beacon
instance. No predicate of the present moving row tested at all
ticks can give the desired answer. The theorem permits even a
predicate inspecting the entire future from its proposed start.

**A fixed laboratory detector remains open.** Site j in the laboratory
visits moving coordinate j−t. The echo eventually leaves it behind.
The obstruction also leaves room for a different preparation that
does not place all inputs along a common orbit.

## Replay

Run `python -m research track_beacon_limit` and
`python -m unittest discover -s tests -p test_track_beacon_limit.py`.
The singleton check uses the age arithmetic and an independent
literal CTS trace. The echo check uses direct Rule 30 updates.
On payload 00100, the input 10100 repeats and 00000 empties at
command 200. The moving strip from −44 to 0 of the first board
at tick 147456 agrees with that of the second at its installation.
The two strips differ at their original time zero. Installation
in this small check reduces ages modulo the period of the tested
strip. The whole compiled examples are covered by the proofs.
