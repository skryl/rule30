# Every other clock computes the next address choice

Two [eastern inputs](BANK_VOTE_EAST.md) differ only at site 33.
Both support unbounded growth. On the high input **an actual CNOT
answer selects the next scan, remains in the field and becomes an
operand of the following CNOT**. All the clock matches participate.
No intervening scans at that clock need to be filtered out.

The answer alternates. This is reusable control with an exact
data path and a very restricted instruction sequence.

## Configuration

Put the low bit of `0xde2d3d3b` at site zero and the high bit at
31. At sites 32, 33, 34 put 0, b, 1. Set both backgrounds to zero.
The two ordinary growing rows have no other high cells. For tests
one may also set initial K at site −18 and R at site −19 and put
arbitrary finite data farther west.

Depth d below means physical site t − d at tick t. Compare the
moving interval from −14 through 34 with its initial contents on
positive multiples of 32. The [first return](../../../Rule30/CouplerStripeSelectBankVoteEastBitFirst.lean)
is P = 262144 for either b. All clock matches are positive multiples
of P. Changes at depth 18 or farther west preserve these dates.

For the two rows without western changes the first read at P
uses depth 17 and writes A = 1. At P + 14 the CNOT gives B = b.
At 2P the low input uses depth 17 again and the high input uses
depth 19. These are the first two record visits on each row.

## A closed path on the high input

With b = 1, each cycle starts at an even multiple T of P. Let K
and R denote the actual cells at depths 18 and 19 at time T.

1. At S = T + P, the first marker is at depth 15. Its scan
   writes A = 1 at depth 17 after 12 ticks. At the same instant
   the neighboring operand at depth 18 equals K. After one tick
   of waiting, a [CNOT](../../../Rule30/CouplerStripeSelectBankVoteEastBitWire.lean)
   writes B = NOT K at depth 18 at tick S + 14.
2. The very next clock is U = T + 2P. Depths 1 through 17
   are blank. The [same moving cell](../../../Rule30/CouplerStripeSelectBankVoteEastBitChannel.lean)
   at depth 18 holds B. If B is high this is the first marker.
   The receiver selects depth 19 and writes its new value into
   the next transfer chain. If B is low the receiver reaches a
   payload at depth 21 or farther.
3. U is already the next cycle boundary. Its key is B. At
   U + P + 12 the next CNOT uses B at depth 18. The
   [feedback theorem](../../../Rule30/CouplerStripeSelectBankVoteEastBitFeedback.lean)
   checks both uses and transport without a sign change. Each
   transport holds for either value given the same eastern
   continuation. The cell can vary between the two observations.

K and R both invert at cycle boundaries. The cell at depth 19
one tick after every receiver is the invariant K XOR R. This
gives both possible saved values on the test rows. On the
ordinary high input the saved value is zero, and low B leads
to arbitrarily deep reads on that one trajectory. The
[unbounded result](../../../Rule30/CouplerStripeSelectBankVoteEastBitResult.lean)
also identifies the receiver's continuing CNOT chain.

## The two independent controls

The low eastern setting uses the same sender and its next
receiver once per four clock matches. Its pair repeats depth
17. The other two clock matches in that cycle are outside this
pair theorem. K still flips each cycle and R stays fixed.

For either setting let K and R be the current values at the cycle
boundary. At the receiver the three cells at depths 17 to 19 are
NOT b, B = b XOR K, and Z = R XOR b. Rule 30 therefore computes

```text
enable = (NOT b) OR B = NAND(b, K)
new depth 19 = Z XOR enable
```

| b | K | CNOT B | Enable | Receiver payload depth |
|---|---|---|---|---|
| 0 | 0 | 0 | 1 | 17 |
| 0 | 1 | 1 | 1 | 17 |
| 1 | 0 | 1 | 1 | 19 |
| 1 | 1 | 0 | 0 | 21 or deeper |

The [eight-input proof](../../../Rule30/CouplerStripeSelectBankVoteEastBitTruth.lean)
realizes both possible raw targets Z for every control pair at
any specified cycle. All input bits are prepared at tick zero.
Every later controller return still follows the same equations.
Western edits can limit the depths reached. Indefinite growth
is proved for the two ordinary rows, and the alternating control
law holds uniformly over all allowed edits.

## Checks and limits

The [kernel check](../../../Rule30/CouplerStripeSelectBankVoteEastBitCheck.lean)
uses [verified temporal columns](../../../Rule30/QueueDialRollSound.lean)
through depth 19, including every period wrap. These finite
calculations fix the starting and returning states. The proofs
of transport, repeated execution and unbounded depth are
mathematical inductions.

The [independent replay](coupler_stripe_select_bank_vote_east_bit.py)
finds the physical clock, tracks the scan pairs and checks
each CNOT, target and restored key in raw Rule 30 windows.
There are no interventions.

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastBitResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_bit
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bit --trials
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bit --through 2097152
```

The controller is fed by its last answer. A deeper receiver has
yet to supply an independently programmable next instruction.
Neither the alternating controller nor the observed invariant
gives a simulation of a general machine.
