# A generated AND chooses two storage addresses

Put the two input bits at sites 62 and 63. On the second tick
the cell at physical site 62 holds their AND. This result selects
where Rule 30 creates two further binary digits. Each of the four
initial rows continues to generate higher digits indefinitely.
[A second construction](RELAY.md) adds another address decision
and feeds a common multiplexer answer to a NOR gate.

| Input | Generated bit | First digit | Next digit | Following digit |
| --- | ---: | ---: | ---: | ---: |
| 00 | 0 | 8 | 120 | 1,705 |
| 01 | 0 | 8 | 120 | 1,705 |
| 10 | 0 | 8 | 120 | 1,705 |
| 11 | 1 | 8 | 114 | 6,184 |

An address j denotes physical site j − t at tick t. Each digit
keeps complementing after a fixed delay. The three columns of
digits have delays 3, 6 and 12 ticks respectively.

The single AND decision causes **both** changes of address. In a
diagnostic copy, flip just its output on the second row of updates.
This exchanges the two paths for every input. Even changing every
cell farther east cannot override the decision. No intervention is
part of the original computation.

[Proof of the first choice](../../../Rule30/CounterBranchSelect.lean) ·
[Second choice](../../../Rule30/CounterBranchSecond.lean) ·
[Higher writes](../../../Rule30/CounterBranchResult.lean) ·
[Replay](counter_branch.py)

## What to run

```sh
python3 -m research counter_branch
python3 -m research counter_branch --flip
python3 -m unittest tests.python.general.test_counter_branch
lake build Rule30.CounterBranchResult
```

Number the low bit of each hexadecimal constant zero. At negative
sites j use bit j mod 36 of `0x65716a7a3`. At sites 0 through 61
use bit j of `0x21be3fc8e06d067e`. Write the two literal inputs,
then zeros forever. The replay includes enough of the periodic
field in the initial row to compute the entire light cone. It
inserts no bits during the run.

The replay compares rows separated by p ticks, with the later
row shifted back into the same address coordinates. It finds
the first differing bit and verifies that it remains the first
difference across a whole delay. The last three columns of the
replay give the first stable comparison times in the sampled runs.
The proofs establish persistence independently.

## How the choice works

Write `z(j,t)` for a bit in address coordinates. Rule 30 becomes

    z(j,t+1) = z(j−2,t) XOR (z(j−1,t) OR z(j,t)).

One high value at j − 1 overwrites the previous value at j.
If j − 1 remains zero, the digit at j instead retains its value
and toggles whenever j − 2 is high.

At tick 2 the four input cases agree everywhere through address 63.
The generated AND is at 64. At tick 6 the common prefix has returned,
and two six-tick traces at 62 and 63, written in time order, are
`111010` and `000000`. The first has even weight, so there are
two possible six-tick traces at 64. The generated bit chooses one.

```text
                             every 6 ticks       every 12 ticks
                 AND = 0   →  flip at 120    →   flip at 1,705
  flip at 8    ↗
  every 3 ticks ↘
                 AND = 1   →  flip at 114    →   flip at 6,184
```

The [finite certificates](../../../Rule30/CounterBranchWitness.lean)
are reference rows used only in the proof. They contain a high
somewhere in every intermediate trace up to the final zero
neighbor. Thus agreement advances at least one address every
period, whatever lies ahead. The first digit to complement at
the new delay is uniquely determined. The two possible phases
of this digit give the same next address. See the
[transfer argument](../../../Rule30/CounterBranchTransfer.lean).
To regenerate the references independently, use
`python3 -m research counter_branch --witnesses`.

## How far the effect travels

The [growth lemma](../../../Rule30/CounterBranchBank.lean) applies
to any digit with a returning western prefix, a zero neighbor and a
complement after p ticks. A second such digit must form farther east
with delay 2p. If the returning prefix grew too far at that delay,
two pairs of adjacent temporal traces would repeat. Inverting the
update to the west would force the original digit to agree with an
earlier position that returns after p ticks. That contradicts its
complement. Iteration gives arbitrarily many protected digits.

Compare two inputs with opposite AND results, or compare one run
with the single changed output. Pick any delay `p = 12 × 2^n`.
After settlement, in **every** p ticks the two corresponding
digits have an update with equal old values, unequal incoming
controls and unequal new values. This even holds when starting
the two observations at different times. For example, on 00 and
11 the two delay-12 digits both hold zero at tick 8,318. One
receives `100` and the other `000`, in increasing address order.
Twelve ticks later the old values are both one.

If the two incoming streams ever agreed forever, the update would
recover earlier cells all the way west, aligned by the two observed
digits. That would preserve the spacing from 8 to the next digit.
The two spacings are 112 and 106. This contradiction also rules
out explaining the two outcomes by a change of phase or origin.

[At identical coordinates](../../../Rule30/CounterBranchSite.lean),
a fresh difference occurs at the nearer address within every 2p
ticks. For the same two runs, at address 1,705 both old values
are one at tick 8,322 and the new values differ. Once the address
passes a given fixed station, differences must reach that pair of
adjacent cells repeatedly.

## Scope

These are two consequences of one computed decision. We have no
proof of a new programmable decision at each higher digit. A difference
between stationary histories also gives no event that signals a halt
on a single orbit. The source here computes a conjunction and then
counts. Universality remains open.
