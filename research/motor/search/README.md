# The controller searches three records

Six independent input cells form three pairs. The [moving controller](../loop/README.md)
skips each 00 until it reaches a nonzero pair. The pair 01 or 10 makes
[site zero](../../quick_library/steer_signal/README.md) signal. A pair of ones ends the search
in permanent silence, even if a later pair would have made it signal.
An all-zero list stays silent too.

The controller performs the same two local Boolean operations on
each reached pair. It produces an OR that determines whether it
resets seven ticks later. It also produces an XOR on the same
uninterrupted orbit. These output cells always have the same
offsets from the current head.

| Pair | Input sites | Full returns before read | OR tick and site | XOR tick and site | First signal when accepted, blank suffix |
|---|---|---:|---|---|---:|
| A | 178, 198 | 7 | 169 at 123 | 183 at 134 | 532 |
| B | 460, 485 | 44 | 983 at 197 | 997 at 208 | 1628 |
| C | 729, 854 | 83 | 1841 at 275 | 1855 at 286 | 2760 |

For example, 00 00 10 makes 83 complete returns before failing the
next reset. The turn occurs at tick 2002. The first completed signal
in a blank-suffix replay occurs at 2760. Changing either bit of the
last pair alone silences the station forever. Changing that pair to
00 also lets the controller make two extra returns.

## What decides a return

At return k the tick is t = 22k and the head begins at j = 19 + 2k.
A reached pair gives its OR at (t + 15, j + 90). If that bit is
zero, all 92 controller cells are restored at tick t + 22 starting
at j + 2. Otherwise restoration fails. The XOR appears at
(t + 29, j + 101), after the reset decision.

A **separate intervention** flips just that OR cell at t + 15.
Every reached pair then reverses its reset decision. This test
establishes a causal role for the OR cell. It leaves open what
further operations the altered row will perform.

The station continuously checks its own trace for
`10?????????0`, with either bit allowed at each question mark.
It receives no reset count, address, pair value or timing advice.
The exact first signal times in the table are numerical results.
Lean proves eventual detection in every accepting case and
permanent silence in every rejecting case.

## Encoding and verification

Use the period-137 left plate, the 30-site head starting at site 19,
the 62-site frame at 49 and a zero right background. The payload
starts at 111, least significant bit first. Its fixed part is

```
0x800000000000000000000000000000000000000000002c900000011e2f3ffc98fca200000010800000000000000000000000000000000000000000004af0
```

Set bits 67, 87, 349, 374, 618 and 743 to the six inputs in order.
Add any finite suffix starting at payload bit 2120, physical site
2231. At every return the payload grows by twenty sites and has
a mathematical inverse. The later records remain usable on the
physical orbit without applying this inverse. The 85 returns in the
all-zero case add 1700 sites.

* [MotorSearchEncoding](../../../Rule30/MotorSearchEncoding.lean) verifies the
  literal cells and suffix.
* [MotorSearchPort](../../../Rule30/MotorSearchPort.lean) verifies the OR, XOR
  and optional one-cell intervention on a whole row.
* [MotorSearchProgram](../../../Rule30/MotorSearchProgram.lean) gives a
  sufficient condition `Reads` for a list of arbitrary length and
  proves the stationary signal equivalence by induction.
* [MotorSearchCone](../../../Rule30/MotorSearchCone.lean) bounds the low
  payload bits needed to verify a visit. The [local table](../../../Rule30/MotorSearchTable.lean)
  and [prefix checks](../../../Rule30/MotorSearchData.lean) use 125 bits at
  each reached record. The latest check needs at most 125 + 24 × 83 =
  2117 initial payload bits.
* [MotorSearchScan](../../../Rule30/MotorSearchScan.lean) proves `autonomous`
  and `count`. [MotorSearch](../../../Rule30/MotorSearch.lean) proves
  `visits`, `intact` and `first_failure` on the same physical orbit.

Run `python3 -m research motor_search --diagnostics` to replay all 64 launches
and all 84 reached one-cell interventions. The ordinary replay checks
each 11-tick pass through the decision and samples site zero through
tick 3120.

This construction realizes three records. Extending it requires
an encoding that keeps presenting another valid pair after every
skip, with no bound on the number of skips. The open suffix here
carries arbitrary data, but these visits never need to read it.
There is no general writable queue or universality proof.
