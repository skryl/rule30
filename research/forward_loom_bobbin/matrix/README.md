# Five raw Bobbin cells decide one exhaustion test together

Give [Bobbin](../fifo/README.md) any five bits followed by
four zeros. Put as many groups of five zeros before those bits as
you want. **On one ordinary Rule 30 orbit, site 0 has three successive
lows iff Bobbin eventually empties.** There is no observation deadline.
Changing any of the five bits changes just one physical cell. All
five matter to the answer.

For example, the middle three runs below start with the same high at
index zero. A later bit can cancel the decision while that first high stays
in place. Each rejected run keeps a thirteen-tick clock forever.

| Raw input | First 000 ends | Bobbin |
| --- | ---: | --- |
| 010100000 | never | survives |
| 110100000 | 1,730 | empties |
| 110110000 | never | survives |
| 100100000 | 1,730 | empties |
| 000100000 | 1,795 | empties |

The physical test is a Boolean decision about the first nonzero group.
Its equivalence with generated queue exhaustion has a restricted input
domain. The same initial row also supports the [external reader](../../../Rule30/ForwardLoomBobbinMatrixReader.lean)
for **all binary inputs**. That reader inspects moving bands at
computed times and recognizes which visits are legal. The local clock
can ring long before a corresponding empty visit. A physical response
to arbitrary generated emptiness remains open.

## Install the input

Start from the same phase-11 [Canal field](../../watch_head_canal/overview/README.md) as
[Stripe](../stripe/README.md). Number groups from zero.
For group j write the five raw bits A, B, C, D, E on these distinct
cells, in order.

    533j + (539, 553, 573, 528, 541)

All five sites start low. No other writes depend on the input values.
For length n, leave absent positions empty and put a high D in group
`floor(n/5)+1`. This fixed marker handles all-zero inputs. At site
`533(floor(n/5)+3)`, write a high, n modulo 5 zeros, the literal
21-bit table `10000 00100 01000 0 00110` and then zeros forever.
The reader can recover the length from the first raised group
boundary and the short gap to the table. The table returns every 256
ordinary ticks on its moving rays.

## What the two systems compute

Consider the first nonzero group, including the end marker if needed.
For any later suffix the physical decision is

    D AND (if E then NOT A else A OR NOT (B OR C)).

The installer never evaluates this expression. [Table](../../../Rule30/ForwardLoomBobbinMatrixTable.lean)
checks all 31 active combinations against local Rule 30 evolution.
The interaction takes place near station 11, 12 or 13 of that group.
Each negative reaches an invariant lock. Each positive starts a
16-cell packet that regenerates every 41 sites on its way west.
[Signal](../../../Rule30/ForwardLoomBobbinMatrixSignal.lean) only needs the
initial row through site 533j+978, before any cells of the next group.

* If D is the only high, the first triple at site 0 ends at
  1,795 + 1,677j.
* For every other accepted group it ends at 1,730 + 1,677j.
* On every rejection even the pair 01 at sites 0 and 1 is absent
  forever. On acceptance it first appears one tick before the triple
  ends.

The [source proof](../../../Rule30/ForwardLoomBobbinMatrixSource.lean) starts
with the one-position FIFO at write position four. At most seven
sweeps put each five-bit case into one of three states. There are
either no highs, a nonempty closed alphabet excluding residue 3,
or a nonempty state that repeats after two sweeps. The cases with no
highs give exactly the expression above, plus the all-zero input.

The four trailing zeros can be replaced by **any** suffix of length
4 modulo 5 whose highs are all at index 3 modulo 5 and whose count
of highs is divisible by 5. Each such high contributes no surviving
digit and the total write phase change vanishes on the first sweep.
The [stationary theorem](../../../Rule30/ForwardLoomBobbinMatrixTriple.lean)
also covers both full input classes in Stripe, including arbitrary
nonempty combinations of the other four positions in every group
when D stays low and the length is 4 modulo 5.

## A limitation at arbitrary distance

[Limits](../../../Rule30/ForwardLoomBobbinMatrixLimits.lean) proves both error
directions outside these conditions. Insert any number of whole
zero groups in the indicated space.

* `00010 … 1000` rings but the FIFO reaches (0, [0]) and survives.
  Replacing the last four bits by 0000 gives the same physical
  answer and an empty queue.
* `10111 … 0100` stays quiet but after eight sweeps the FIFO has
  no highs left.

Thus two tapes of the same length can agree for an arbitrarily long
prefix and require different answers. The first group cannot settle
all possible suffixes.

## Replay

```sh
make orbit_fast
python -m research forward_loom_bobbin_matrix 110100000
python -m research forward_loom_bobbin_matrix 110110000 --through 20000
python -m research forward_loom_bobbin_matrix 000101000
python -m unittest discover -s tests -p test_forward_loom_bobbin_matrix.py
lake build Rule30.ForwardLoomBobbinMatrixLimits
```

The tests run all 32 combinations on the raw Rule 30 engine and check
the packet or lock certificate, every detector tick up to the stated
limit, the moving program and an independent FIFO calculation.
