# Every finite eastern input retains the growing scan

The [growing two-output selector](BANK_VOTE_RISE.md) used a fixed
32-cell initial word. A change to its west can eventually block
progress past the changed cell. There is a different place for the
input. **Every finite binary string placed to the east preserves an
infinite sequence of advancing reads and writes.** The word is
restored at every selected launch.

This gives an injective encoding into trajectories with the same
physical operations. Which algorithms these trajectories can run
remains open.

## Initial row and clock

Start with `0xde2d3d3b`, low bit first at sites 0 through 31.
Write the input at sites 32 onward, in increasing site order.
Put one high immediately after its last bit, even for the empty
input. Both infinite backgrounds are zero. For input length n the
last high is at j = 32 + n. Its location distinguishes lengths
even when the input ends in zeros. The
[encoding theorem](../../../Rule30/CouplerStripeSelectBankVoteEastSeed.lean)
proves injectivity.

In the frame moving east at speed one, test the initial contents
of the interval from −14 through j on positive multiples of 32.
This comparison window grows with the input. The
[clock theorem](../../../Rule30/CouplerStripeSelectBankVoteEastClock.lean)
shows that matches occur exactly at the positive multiples of
some P ≤ 2^(j+14). The rightmost high stays high. Every doubling
extends a return at least one site west. A first return exists,
and subtracting it from any later return gives another return.

At each match find the nearest high west of the origin. A record
means that this marker lies strictly farther west than at any
earlier match. The [records](../../../Rule30/CouplerStripeSelectBankVoteEastRecord.lean)
occur exactly at P, 2P, 4P, ... . Indeed, each doubling clears
the previous marker, while every positive odd multiple of a
return reproduces its marker. This argument uses the blank
initial western half-line. It allows arbitrary eastern data.

## The physical operations

A record at time S has marker depth 2k − a with a equal to zero
or one. A moving pair starting at physical sites S and S + 1
travels west through high pairs to its first miss at elapsed k.
The eastern cell at the miss gives the complement of a. The scan
fetches the bit at depth D = 2k + 1 and writes its complement A
back to D after k + 3 + a ticks.

The [scan proof](../../../Rule30/CouplerStripeSelectBankVoteEastScan.lean)
uses the fact that left-moving rays through site 31 are independent
of the extra cells farther east. This comparison is made on the
launch frame. It only justifies the rays used in this operation.
The original 2048-tick vote circuit need not survive the extension.

A first [CNOT](../../../Rule30/CouplerStripeSelectBankVoteEastLink.lean)
produces B at D + 1 at most five ticks later. Both A and B finish
before 2S. The high at j supplies the beacon for all later guards.
Thus the two measured bits are the first outputs of a continuing
[physical chain](../../../Rule30/CouplerStripeSelectBankVoteEastChain.lean).

At 2S the same payload can be used once more with a fixed polarity.
Otherwise D and D + 1 are the first two possible marker cells.
Their OR is `(A XOR p) OR (B XOR q)` for two signs fixed by the
eastern continuation and rank. The next ordinary tick XORs that OR
into D + 2. A true result of the OR selects D + 2 and feeds the
written value into the next chain. A false result skips it.
Every two records advance at least one slot.

The [main proof](../../../Rule30/CouplerStripeSelectBankVoteEastResult.lean)
quantifies first over the entire binary input and then over
arbitrarily many records on its one trajectory. The
[truth-table proof](../../../Rule30/CouplerStripeSelectBankVoteEastTruth.lean)
separately quantifies over finite tests at arbitrarily deep
advancing records. Changes to just three initial cells west of
the origin realize all eight choices of A, B and the target bit.
Those test rows need only preserve the selected transition.

## Independent replay

The [native check](coupler_stripe_select_bank_vote_east.py)
tests clock matches directly, locates each first pair miss and
reads both physical answers. It selects records by marker depth
before comparing their dates with doubling. For the input
`01111` it finds eight clock matches through tick 1048576 and
the following four records.

| Tick | Marker depth | Payload depth | A | B |
|---|---|---|---|---|
| 131072 | 15 | 17 | 0 | 1 |
| 262144 | 21 | 23 | 1 | 1 |
| 524288 | 25 | 27 | 1 | 0 |
| 1048576 | 26 | 27 | 0 | 1 |

In a separate test, the two inputs `00` and `01` differ only at
site 33. Both first return at tick 262144 and write A = 1 at
depth 17. The first CNOT gives B = 0 and B = 1 respectively.
At tick 524288 the first input selects depth 17 again and the
second selects depth 19. These specific numbers are finite replay
results. The proof of indefinite growth covers both inputs.

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east --through 1048576 --trials
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east --word 01 --through 1048576
```

The clock test and record comparison describe how to identify
these events. They never issue signals to Rule 30. The eastern
word is restored, but no general rule for interpreting it as
instructions or for preserving a logical tape through all these
writes has been proved.
