# Two address decisions and one common output

Three literal cells Q, R and S select two successive storage addresses.
First, Q AND R decides where the first clock digit forms. In the high
branch, the stored S decides where the next digit forms. That second
digit carries **Q if S is zero, R if S is one**.

Another copy of the same answer controls a NOR gate at a common
location. It does not need a reader to decide which branch to follow.

Here ray j means site j−t at tick t. The cells below all follow
unmodified Rule 30. The first digit flips every six ticks, the second
every twelve. Results in the last column are at tick 46,224 + 24n,
for any nonnegative n.

| Q | R | S | First digit | Second digit | Answer |
|---|---|---|---:|---:|---:|
| 0 | 0 | 0 | 110 | 22,501 | 0 |
| 0 | 0 | 1 | 110 | 22,501 | 0 |
| 0 | 1 | 0 | 110 | 22,501 | 0 |
| 0 | 1 | 1 | 110 | 22,501 | 1 |
| 1 | 0 | 0 | 110 | 22,501 | 1 |
| 1 | 0 | 1 | 110 | 22,501 | 0 |
| 1 | 1 | 0 | 17 | 7,727 | 1 |
| 1 | 1 | 1 | 17 | 7,677 | 1 |

The three possible layouts have different spacings. Every higher
clock retains evidence of the spacing, even if sampled without a
shared phase.

## What makes the decisions causal

At tick 2, ray 1 carries Q AND R. All four Q,R combinations and
both choices of S give exactly the same values farther west. This
bit alone then fixes the first address, **whatever values occur
farther east**. The physical reason is that every intermediate ray
goes high at least once per period. A high forces its eastern neighbor
to forget the old bit. Eventually the first zero column allows a
difference to persist.

With Q and R high, the two S histories agree through ray 1,576
by tick 46,224. Six ticks later, ray 1,577 reads S. Changing that
one bit exchanges the two possible next addresses. Again every cell
farther east can be arbitrary. The [forcing theorems](../../../Rule30/CounterBranchRelayDecisions.lean)
quantify over all these continuations. The independent replay also
checks the two changes directly, in separate diagnostic runs.

The [first difference](../../../Rule30/CounterBranchRelaySplit.lean)
between the two choices of S is known at **every** tick from 46,224.

| Q R | First effect of S |
|---|---|
| 00 | No effect through ray 22,501 |
| 01 or 10 | Ray 22,501 |
| 11 | Ray 1,577 |

The second address therefore depends on S even in the branch
where the output is the constant one. Location and content carry
different information.

## The common gate

At each date in the table, the following bits occur together.

| Ray | Value |
|---:|---|
| 1 | Q AND R |
| 1,580 | Q AND R AND S |
| 22,505 | 1 |
| 22,506 | F, the multiplexer answer |
| 22,507 | B, equal to Q OR R for S low and Q AND R for S high |

On the next tick, ray 22,507 becomes NOR(F,B). As Q,R,S vary,
all four pairs F,B occur. Three ticks after the table date, the
same F is visible on ray 22,501 in **all** eight runs. The
[contact proof](../../../Rule30/CounterBranchRelayContact.lean)
checks these readings and the full 24-tick return through 22,508.

There is also a [recovery bound](../../../Rule30/CounterBranchRelayReceiver.lean).
At a table date keep everything through 22,501 and allow any
continuation to the east. After 168 ticks the original behavior
through 22,508 has returned permanently. That bound allows a full
24 ticks per cell. The recovery claim concerns agreement of the
evolving prefixes, with no subsequent corrections.

## What reaches growing memory

Compare any two runs using different second addresses. For every
n ≥ 0, each produces a higher digit of half-period 24 × 2^n.
Choose sufficiently late starting times independently. Within one
half-period the digits perform different writes on equal old values.
Half a period later they do so again with the other old value.

If the driving histories could agree, the local rule would recover
the whole earlier prefix to the west, aligned at those two digits.
That would preserve the distance between the first and second digits.
The three distances are 22,391, 7,710 and 7,660. They cannot agree
across the different layouts. See the [spacing argument](../../../Rule30/CounterBranchRelayImpact.lean)
and the [earlier single decision](README.md).

There are also [recurrent differences at identical sites](../../../Rule30/CounterBranchRelayStation.lean).
In particular, the two histories differ arbitrarily late at every
stationary two-cell port. This compares two histories. It supplies
no criterion for termination of one arbitrary program.

The repeated operations come from one finite initial selection.
The next challenge is to make a later result choose a fresh address
while earlier data remain available.

## Reproduce the orbit

Use the [initial row](counter_branch_relay.py) with sites −134 through
7 given by these bits, low bit first.

```text
0x36124bd4279787bd64d720501267d709de3b + Q × 2^133 + R × 2^134 + S × 2^139
```

The only free sites are −1, 0 and 5. Use zeros to the east. To the
west use bit (j + 134) mod 498 of the fixed integer WEST in the
replay. Its alignment and six-tick return are [proved](../../../Rule30/CounterBranchRelayField.lean).

```sh
lake build Rule30.CounterBranchRelayStation
make orbit_fast
python3 -m unittest tests.python.general.test_counter_branch_relay
python3 -m research.general.counter_branch.counter_branch_relay
```

The [packed definitions](../../../Rule30/CounterBranchRelayBits.lean),
[physical step](../../../Rule30/CounterBranchRelayPacked.lean) and
[clock criterion](../../../Rule30/CounterBranchRelayRail.lean)
justify the [kernel-checked calculations](../../../Rule30/CounterBranchRelayCompute.lean).
[Outcomes](../../../Rule30/CounterBranchRelayOutcomes.lean) and
[recurrence](../../../Rule30/CounterBranchRelaySequence.lean)
turn the finite checks into statements for every cycle. The
[tests](../../../tests/python/general/test_counter_branch_relay.py)
separate native autonomous runs from diagnostic flips.
