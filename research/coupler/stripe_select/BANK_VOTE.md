# Returning both outputs of a conditional write

A 32-cell patch on zeros runs this operation indefinitely. A
sender emits a stored bit q. A receiver that has just emitted
its own bit r enables a second write iff q is high. The other
operand p controls whether to toggle. Two cells at tick 15 supply
the operands for the next round.

All three initial bits are independent literal cells. Bit i of
the following integer goes at physical site i, low bit first.

```text
0xde0d3d31 + 2p + 8q + 0x200000r
```

## A physical write

Each round begins at tick T = 2048k. In the following table,
ray j at local tick v means physical site T + j − v at tick T + v.
The sender uses ray 3 and the receiver uses ray 27. Both follow
the [same local command convention](BANK_LATCH.md).

| Local tick | Observation |
|---|---|
| 0 | The sender reads q. |
| 1, 2, 3 | Rays 6,7 show 01 then two copies of q. Ray 8 goes from high at 2 to NOT q at 3. |
| 11 | The receiver holds r and emits NOT r in the odd polarity. Rays 25,26 read NOT q and 0. |
| 12 | The receiver idles with r still present. Rays 25,26 read p and 0. Rays 30,31 show 01. |
| 13 | Rays 30,31 hold two copies of NOT r. The receiver enables iff q, toggling iff q AND p. |
| 14 | The receiver stores r XOR (q AND p). Rays 30,31 show 01 iff q. |
| 15 | Ray 31 gives p′ and ray 33 gives q′. When enabled, rays 30,31 hold two copies of p′ beside a high on ray 32. |
| 16 | On the enabled branch ray 32 reads NOT p′. |

For the local decoder take U,C,D at rays 29,30,31. The raw
value R is C OR (U AND D). The logical stored bit is R XOR
(v mod 2). A write is enabled when U differs from R. It toggles
when enabled and ray 27 differs from R.

## Closing the path

The two output cells at physical sites T + 16 and T + 18 have
the following values on **every** branch.

```text
p′ = p XOR NOT(q AND r)
q′ = q XOR r
```

When enabled, p′ is the complement of the new receiver bit.
On the idle branch the receiver keeps r while ray 31 gives
NOT p. The complete value of the receiver at tick 14 therefore
has a different role from the bit at ray 31. The fixed parameter
r returns unchanged.

Follow the right-moving frame from here. At tick T + 15, the
half-line starting at T + 16 is a finite word on zeros. It has
the form below, again with the low bit first.

```text
base = 0x52c7fa40 when r = 1, otherwise 0x52d68f18
word = base + p′ + 2(q′ XOR r) + 4q′
```

For every choice of p′,q′,r this word carries p′ and q′
unmasked to physical sites T + 2048 + 1 and T + 2048 + 3
respectively, with any western continuation. The intervening
check bit is the old q. Changing either output alone with its
strict eastern suffix unchanged would change the corresponding
input at the next round. That last statement is a diagnostic
test of causal dependence. The running construction makes no
edits.

The whole eastern block is restored with the new operands.
A single auxiliary bit at site T, initially high, toggles only
when q = r = 0. It remains high whenever a high q needs it for
the second emission. Induction gives the write and return on
every round of one orbit.

## Scope and checks

The value 2p + q advances by 2 + r modulo four. At r = 1
the machine visits all four states, reusing each new low bit
as the next enable and each new high bit as the next operand.
This is a finite counter with a conditional physical write.
It leaves open both a programmable return law and coupling to
unbounded writable storage.

[VoteResult](../../../Rule30/CouplerStripeSelectBankVoteResult.lean)
assembles the indefinite proof. The Lean kernel checks the
finite transitions by the [packed recurrence](../../../Rule30/CouplerStripeSelectBankVotePacked.lean).
[Feedback](../../../Rule30/CouplerStripeSelectBankVoteRoute.lean)
and [sensitivity](../../../Rule30/CouplerStripeSelectBankVoteSensitivity.lean)
give the two return statements.

The independent replay samples full Rule 30 light cones. The
optional diagnostics run two separate single-cell changes after
observing tick 15.

```sh
lake build Rule30.CouplerStripeSelectBankVoteResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote --cycles 8 --diagnostics
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote
```
