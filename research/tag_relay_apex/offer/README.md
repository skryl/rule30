# An eastern input for a literal 0110

Every 11,961 ticks a stationary [Apex](../overview/README.md) receiver
tests actual Rule 30 cells in its eastern region. A guarded `0110`
locks the receiver, even after erasing either one of its two highs.
A guarded `0000` or `1000` leaves it waiting. A single fixed sensor
at −884 continues announcing every successful lock forever.

This uses [Eye](../../hidden_tile/holly_apex_eye/README.md)'s launch and nine-sample
alarm with a new 169-tick landing. The rule is identical on every visit.
The entire initial region from site 29 onward is unrestricted. No
patch encoding or independent choice of later polls is presumed.

## The poll

At offset 11,792 of visit k, site 84 is an active-low guard.
Sites 85 through 88 hold data a, b, c, d in increasing coordinate order.
Receipt requires both the guard and a to be low, and at least one of b
and c to be high. Site 88 is free. The complete accepted language
under a low guard is therefore

```text
0100  0010  0110  0101  0011  0111
```

On the restricted alphabet of ordinary symbols, flags and their
erasures, receipt distinguishes a surviving flag from `0000` and
`1000`. A high guard rejects every payload.

The current register supplies a two-site header at 82 and 83. In the
waiting state it is 01. The latched state supplies 11. Key 257579
on 21 bits for nine ticks and ten 612993 spins implement the sticky
decision. The first alarm starts at the next return. At each candidate
start the detector requires highs at offsets 19, 424, 515, 617,
1006, 1309, 1612 and 1915, with a low at 2115, all at −884.

## Why the guard matters

Moving the data one site west against the high header bit would leave
an exact obstruction. Put an infinite repetition of `0110` or of
`1000` immediately east of a common high, with any identical cells
farther west. One Rule 30 tick gives **identical entire rows**. Future
observation cannot separate these two inputs in that alignment.
This applies to arbitrary input rays. It does not assert that the two
particular periodic rays are reached from a given initializer.

## A finite replay with a genuine second packet

Use `01100110000011011` at sites 29 through 45 followed by zeros.
The first sampled data are `0110`. Clearing both highs there yields
the following run. The single intervention is at tick 11,792.

| Poll tick | Guard | Before intervention | Presented |
| ---: | ---: | --- | --- |
| 11792 | 0 | 0110 | 0000 |
| 23753 | 0 | 1010 | 1010 |
| 35714 | 0 | 0110 | 0110 |

The next alarm starts at 35,883. Without intervention or with only
one high erased it starts at 11,961. Subsequent announcements are
11,961 ticks apart. The finite traces are raw replay checks. The
Lean proof supplies all subsequent return and detection laws under
their stated hypotheses. There is no proof that a general moving
cyclic-tag queue presents these words at the required sites.

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_offer
python3 -m research tag_relay_apex_offer --erase
python3 -m unittest discover -s tests -p test_tag_relay_apex_offer.py -v
lake build Rule30.TagRelayApexOfferWrite
```

The namespace is `Rule30.TagRelay.Apex.Offer`.

* [checked](../../../Rule30/TagRelayApexOfferCode.lean) covers every header,
  guard and payload combination and every continuation farther east.
* [returned](../../../Rule30/TagRelayApexOffer.lean) establishes the new
  stationary state on the original row.
* [western, actual, rolling and repeated](../../../Rule30/TagRelayApexOfferRun.lean)
  give the periodic control, literal geometry and exact all-time
  unclocked criterion on the autonomous trajectory.
* [language, receipt and indistinguishable](../../../Rule30/TagRelayApexOfferWrite.lean)
  prove the full accepted language, the response at each return
  under arbitrary replacements east of the header, and the collision.
