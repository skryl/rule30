# Finding every conditional write from a spatial word

The [two-output circuit](BANK_VOTE.md) has a fixed local start
test. At every tick t read the 38 cells from physical site t − 6
through t + 31. Read the western cell as bit zero. The **same
test** accepts exactly the ticks 0, 2048, 4096, ... on all eight
inputs. It needs no previous frame, stored parameter, counter or
phase. The six extra cells start blank. All cells farther west
may initially contain arbitrary data.

## Test

Separate the window into a high 28-bit word H and a low 10-bit
word L. Accept when either condition holds.

- H = 0xde2d3d3.
- H = 0xde0d3d3 and L belongs to the 64-element initial class.

The initial class is a fixed bit mask. Bit L in the
[replay](coupler_stripe_select_bank_vote_clock.py) or the false
branch of [mask](../../../Rule30/CouplerStripeSelectBankVoteClockBins.lean)
gives membership. No table of times or inputs is needed.

## Why the test is exact

The high word is autonomous because the eastern continuation
stays blank in this frame. With r high the first word returns
after 2048 ticks. With r low the second returns after 1024.
The [first-return check](../../../Rule30/CouplerStripeSelectBankVoteClockTail.lean)
checks the whole interval before each return, excluding **both**
words throughout it. Hence only the shorter cycle needs a
second test.

For r low start from each of the four choices of p and q.
At successive returns of the high word collect the 10 low bits
in two classes, according to whether the number of returns is
even or odd. These classes have 64 elements each. Lean verifies
that they are disjoint, all initial values are in the first one
and 1024 Rule 30 steps send every member of either class to
the other. [Induction](../../../Rule30/CouplerStripeSelectBankVoteClockParity.lean)
then identifies every other return by a single spatial test.

[The result](../../../Rule30/CouplerStripeSelectBankVoteClockResult.lean)
recovers the entire conditional write at every match. Both output
cells from 15 ticks later supply the new operands at the next
match. This identifies the starts in an east-moving window. The
operation itself runs autonomously. The test gives no unbounded
controller or general halting signal.

## Replay

The independent program reconstructs both classes and samples
every tick of each full Rule 30 orbit through the requested
number of cycles. Sixteen cycles include all the low-word
classes on the four slower trajectories.

```sh
lake build Rule30.CouplerStripeSelectBankVoteClockResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_clock --cycles 16
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_clock
```
