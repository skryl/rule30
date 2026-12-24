# Local contacts select the linked visits

The [two-output selector](BANK_VOTE_RISE.md) uses visits at
131072, 262144, 524288, ... . The field contains many other
scans. A passive observer now follows **exactly** the intended
sequence on the original seed. It never receives a list of
dates, depths or signs.

One moving point follows the record. A clock at the eastern
edge launches westbound flags. Each flag uses only the current
pair of Rule 30 cells to decide whether to move. The record
changes course when a flag passes it. All communication is
local. The flags are additional observer state and their
simultaneous number is provably unbounded.

## How to follow the operations

Start with the 32-bit word `0xde2d3d3b` at sites 0 through 31,
low bit first, and zeros elsewhere. The observer can follow
these instructions without counting elapsed ticks between launches.

1. At the right-moving origin, use the 29-cell pattern in the
   [depth scan](BANK_VOTE_DEPTH.md) and require zeros at depths
   3, 5, 10, 12 and 13. Each positive match creates one flag
   at the origin. A flag at site i moves to i − 1 on the next
   tick if sites i and i + 1 are both high. Otherwise it expires.
2. Start the record point at site −14, moving east, with its
   side bit low. A flag compares its pair to the record when
   the record coincides with site i plus the side bit. With
   side zero, accept only if both cells are high. With side one,
   accept if the eastern cell is high.
3. On acceptance follow the westbound pair to its first miss,
   including a miss right at contact. A low eastern cell sets
   the new side to one. A high eastern cell sets it to zero.
   Start the next eastward motion at the western site plus
   the new side bit.
4. The miss is at a physical tick T. Let I be the site of the
   new record at T and a its side bit. Read A at I + 2 after
   3 + a ticks. At the same time start testing the guard at
   I + 3. While it is high move the guard test one cell east
   per tick. On the first low, read B one tick later one
   cell west of that guard position.

The [capture proof](../../../Rule30/CouplerStripeSelectBankVoteTrackCapture.lean)
identifies A and B with the actual scan answer and following
CNOT result. This takes at most nine ticks after the miss.
The next contact cannot interrupt this collection.

After the first record, the duration of the westward ride
classifies the next operation. A miss at contact repeats a
slot. A miss one tick later selects the next slot. If the pair
is still high then, the scan skips at least one slot. Thus one
extra tick of local observation is enough for the
[nonlinear decision](../../../Rule30/CouplerStripeSelectBankVoteTrackDecision.lean)
on the preceding A and B. Their transport signs need never
be computed by the observer.

## Why every accepted flag is correct

Write H = 131072. The positive clock matches are precisely all
positive multiples of H. The record is the nearest high
**marker**, which can differ from the payload by one or two
cells. With marker depth 2k − a the record meets a flag k
ticks after that flag was launched. The two cells examined
there distinguish a deeper marker even when its payload
slot is unchanged.

For P = H × 2^m the prefix through the marker at P returns
after 2P ticks. Every positive odd multiple of P therefore has
that same marker. Each clock before 2P is an odd multiple of
some earlier or equal rank. No intervening clock can pass
the current record. At 2P the old marker has cleared, and
the new marker lies strictly deeper. That flag passes.

This argument also covers the initial patches in the
three-cell input test through the chosen transition.
[The exact sequence](../../../Rule30/CouplerStripeSelectBankVoteTrackPath.lean)
and [the two recovered outputs](../../../Rule30/CouplerStripeSelectBankVoteTrackReport.lean)
are proved for the original seed. [The input theorem](../../../Rule30/CouplerStripeSelectBankVoteTrackResult.lean)
covers all eight combinations of the earlier answers and
the independent later target at arbitrarily deep advancing visits.

## Where the state lives

The [flag update](../../../Rule30/CouplerStripeSelectBankVoteTrackFlag.lean)
is a fixed local rule for an external observer. The
[space proof](../../../Rule30/CouplerStripeSelectBankVoteTrackSpace.lean)
shows that, for any n, some tick has at least n flags at
distinct sites. A sufficiently deep return copies all the previous
flags into a later interval while a fresh flag is still moving
farther west. This can be repeated without limit.

The record point and flags never change Rule 30. The proof
identifies a specific growing path of physical gates. It gives
neither a bounded-memory detector nor a universal program encoding.

## Replay

The [native check](coupler_stripe_select_bank_vote_track.py)
finds the clock matches by testing the raw word on every tick.
It then follows the local comparisons in finite, disjoint
sample windows. The proof allows overlapping flag lifetimes.
Through tick 1048576 the first eight clocks give these results.

| Accepted launch | Contact | Miss | Payload depth | A,B |
|---|---|---|---|---|
| 131072 | 131079 | 131080 | 17 | 0,0 |
| 262144 | 262152 | 262153 | 19 | 0,0 |
| 524288 | 524297 | 524298 | 21 | 0,1 |
| 1048576 | 1048586 | 1048587 | 23 | 0,0 |

The other four launches at 393216, 655360, 786432 and 917504
fail to pass. The eight literal input tests at the first
transition include two skips, one to depth 21 and one to 23.

```sh
lake build Rule30.CouplerStripeSelectBankVoteTrackResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_track --through 1048576 --trials
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_track
```
