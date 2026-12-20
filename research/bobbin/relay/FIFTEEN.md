# Increment, hold and decrement on one schedule

The initial row contains five header cells and a stream of two-bit
orders. Each bit occupies a 237-cell record. All orders advance by
474 rays and 45 inverse scans. The register can grow beyond any fixed
bound. Lean proves the result for every prefix that never decrements zero.

| Record choices | Operation | Required starting count |
| --- | --- | --- |
| 00 | Subtract one | Positive |
| 01 | Keep the count | Any |
| 10 | Keep the count | Any |
| 11 | Add one | Any |

For example, the orders `11 11 01 00 10 00` take the register through
`0 → 1 → 2 → 2 → 1 → 1 → 0`. Each order is an independent choice in the
initial row. Beyond any finite program the same 237-cell record can
repeat forever. A tail of repeated 11 orders grows forever. A tail of
00 eventually violates the guard. A repeated 01 tail holds the count.

This is an unbounded **scripted counter**. Its raw zero test does not yet
select which of the two full records the next order uses. Reading a
moving site at a scheduled tick also differs from detecting a stationary
alarm. Neither the guard nor stopping is enforced by an observer editing
the row.

## How a record works

At tick t, ray i is site t−i. Let a scan be the inverse of one forward
Rule 30 update in ray coordinates. Across a cut, write 0, 1 and 2 for
the cold, warm and hot carries in successive scans. The count i has
the following vertical profile.

```text
U = 212020212121210       M = 02122
i = 0      M ...
i = 1      U M ...
i = 2      U U M ...
```

The header bits in increasing ray order are 11100. They produce M.
There is no assumption on the trits after the marker. Crossing either
record with U reproduces U and restores every bit of the record. The
two records differ in their effect on M.

```text
              record 0                   record 1
U^i M   ─────────────────▶  U^(i+1) M        or   U^(i+2) M
```

Thus two records with bits a,b add 2+a+b pulses before their marker.
Advance 45 scans to consume three pulses. The net change is a+b−1.
The guard ensures these pulses exist. Every later record sees three
complete pulses, so it returns exactly to its installed form. Induction
proves that arbitrary legal orders can follow.

The search began by finding periodic profiles that allow a choice of
raw records. The older [seven-trit count](RIGID.md) forbids these two
different large-count changes at equal cost. In a periodic profile let
O be the mask of nonzero trits and H the mask of hot trits. For the
next ray's hot bits Y we need Y[t] XOR Y[t−1] = O[t] with cyclic
indices. The new open mask is Y OR H. An even number of open trits
gives two candidates. Keeping paths that return to a periodic profile
produces a graph of possible stock. The two successful records use
segments of lengths 3, 7, 9 and 27. The Lean certificates include every
segment boundary.

For the marker, an unknown extension must obey two local restrictions.
A warm trit must follow a hot trit whenever both are present. The triple
220 cannot occur. The proof checks that one horizontal cell preserves
these restrictions. It branches over all allowed extensions needed
by each segment, so a simulated finite tail is never an assumption.

## What the observer sees

Number the orders from zero. Just before order j set n = 5+474j.
At tick 2^(n+474)−(45j+1) the following three bits are present together.

| Ray | Meaning |
|---|---|
| n−1 | 1 if the current count is positive, 0 at zero |
| n+30 | First order bit |
| n+267 | Second order bit |

At the same ray n−1 and 15r ticks earlier the first bit is 1 if
the count exceeds r, for 0 ≤ r ≤ count. No value is promised beyond
the marker. All these samples are on one unmodified orbit. Even the
first sample time is enormous. The replay evaluates the exact inverse
identities using bit-parallel XOR over scan depths.

## Check the result

```sh
lake build Rule30.BobbinRelayRailFifteenPhysical
python -m research.bobbin.relay.bobbin_relay_rail_fifteen 11 11 01 00 10 00
python -m unittest tests.python.bobbin.test_bobbin_relay_rail_fifteen
```

* [Legal triples and the certificate checker](../../../Rule30/BobbinRelayRailFifteen.lean)
* [Both record constants and the pulse invariant](../../../Rule30/BobbinRelayRailFifteenWords.lean)
* [One-pulse](../../../Rule30/BobbinRelayRailFifteenSlow.lean) and [two-pulse](../../../Rule30/BobbinRelayRailFifteenFast.lean) marker certificates
* [Induction on the count](../../../Rule30/BobbinRelayRailFifteenCount.lean)
* [Preservation of all unread orders](../../../Rule30/BobbinRelayRailFifteenProgram.lean)
* [Raw contacts, increasing dates and infinite growth](../../../Rule30/BobbinRelayRailFifteenPhysical.lean)
