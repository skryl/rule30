# A generated zero decision selects another unbounded comparison

One finite initial row encodes a weighted formula program, compact
count inputs, and any finite series of independently programmed signed
sums. A physical cell goes high exactly when the first total is zero.
That cell controls the next arithmetic block. The new sum enters a
fresh zero test, whose result controls the following block. The
periodic exterior can keep growing a fresh count after the last test.

For example, supply two pairs of lists of input bits. The first
decision chooses one of the pairs. Subtract the number of high bits
in its first list and add the number in its second. If the final
balance is nonnegative, the next control is high exactly when those
counts agree. Either list can be arbitrarily long. The other pair is
ignored. If both choices are legal, changing the one control cell in
a separate diagnostic changes the next decision **exactly when the
two comparisons give different answers**. The difference persists
at every later positive report on the periodic growth stock.

All inputs are literal pins or constants. The natural execution
uses one unchanged Rule 30 orbit. The dates and sites of the control
cells depend only on program shape. Reading them externally is not
a halt test.

There are two major limits. A test consumes the count, passing one
bit into the next block. Each additional test after an arithmetic
block also multiplies the accumulated age by at least ten. Every
such test is laid out in advance. The periodic operation after them
preserves just one control and never calls another test.

## An unscaled zero test

The [previous test](TWENTY_THREE_PRIME_FLAG.md) multiplied every
weight by five. Here a compact literal contributes 13 pulses and one
extra if high. Its 232 rays are the tile words `0 01 00001101011` for
zero and `0 2 00001101011` for one. They differ at offset 21 on the
two-tick-shifted initial row. A [weighted tally](TWENTY_THREE_PRIME_TALLY.md)
of width W and base fee F, followed by L compact inputs, reaches
ray N = 36 + W + 232L with J + S pulses. Here J = 1 + F + 13L and
S is the original weighted score plus the number of high compact inputs.

After consuming J periods, use the same zero test at any nonnegative
count i and any of the five starting labels. The first reset and
[six-count switch](../logic_return/Prime.md) leave min(i,5) pulses.
The new amplifier is the passive word `32101110010200232`. It returns
both labels to 4. Label 3 adds 22 pulses and label 1 adds 26.
Allow 22 periods, so a positive count now has at least five pulses.
The next switch saturates. A final reset and switch align the duration.

| Stage | Cumulative rays | Ticks | Zero | Positive |
|---|---:|---:|---|---|
| Reset and switch | 456 | 316 | 0, label 3 | min(i,5), label 1 |
| Amplifier | 872 | 580 | 0, label 4 | min(i,5)+4, label 4 |
| Second switch | 1,136 | 764 | 0, label 3 | 5, label 1 |
| Third reset and switch | 1,592 | 1,080 | 0, label 3 | 5, label 1 |
| Carry | 1,682 | 1,140 | 0, high | 5, low |

The entire test lasts 95 periods and restores its continuation.
A [shield](../../general/complexity/SHIELD.md) of 168(J + 95) rays
followed by the 994-ray [equalizer and inverter](TWENTY_THREE_PRIME_FLAG.md)
allows the next signed program to use independent inputs. The initial
row begins two ticks into the raw construction.

## Where the next control acts

Measure marker age A in twelve-tick periods. Write R for the boundary
ray. At the first marker and at every subsequent marker the following
formulas give the control coordinates.

```
A = 10(J + 95) + 60
R = N + 1,682 + 168(J + 95) + 994
t = 12A − 2
z = t − R
control tick = t + 9
control site = z − 1
```

Each block contains m ordinary [signed operations](TWENTY_THREE_PRIME_MOTION.md)
of 5,850 rays. The incoming control and the independent literal choose
the charge digit and the new control. Subtract one from the digit to
obtain the signed change. The literal of operation k, numbered from
zero, is at −R − 5,850k − 1,323 at time zero. Intermediate sums can be
negative. A block ends with a 240-ray latch returning the final label.
The new test acts on this block's cumulative sum. Its correctness
requires only that the sum be nonnegative at the end.

```
N′ = R + 5,850m + 240
J′ = A + 334m + 14
A′ = 10A + 1,150 + 3,340m
R′ = R + 21,228 + 168A + 61,962m
```

For the selected comparison, group instructions in the order low
subtractions, low additions, high subtractions, high additions. The
charge tables in order 00, 01, 10, 11 are `1011`, `1211`, `1110` and
`1112`. All next-bit tables are `0011`, preserving the selection. In
a general block both tables may vary independently at every operation.

After the last test there can be any finite signed program, then the
5,850-cell periodic growth supply. The opposite background is zero.
With an empty final program, every positive visit k reports the final
decision at tick t + 4,008k + 2,499 and site z − 1,842k − 1,049.

## Lean proofs

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascade`.
The namespace is `SixPulse.Command.Cascade`.

| Module suffixes | Results |
|---|---|
| `Amplify`, `Test`, `Install`, `Signal` | `amplify`, `binary`, `test`, `shield`, `ready` handle all counts, labels and initial ages. |
| `Latch`, `Record`, `Block`, `Advance`, `Program` | `execute`, `signs`, `run`, `AtPoint.walk`, `AtPoint.force`, `Point.growth`, `Point.cost`, `AtPoint.follow` give signed arithmetic and iteration. |
| `Credit`, `Source`, `Pins`, `Patch`, `Lane` | `Head.launch`, `Head.positive`, `Patch.all`, `grouped`, `literal` connect the physical layout to the execution proof. |
| `Input`, `Board`, `Layout`, `Seen` | `Header.budget`, `east`, `west`, `projection`, `visit`, `read`, `force` give the actual board and its decision cells. |
| `Tail`, `Orbit` | `Seen.observe`, `signed`, `grow`, `Header.terminal`, `report`, `intervention` give every later visit on the same stock. |
| `Compare`, `Select` | `Compare.delta`, `endpoint`, `choose`, `forced`, `sensitivity` give both signed comparisons and the exact intervention criterion. |

## Physical replay

```sh
make orbit_fast preload_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cascade --bit x 1 --bit y 1 --bit z 1 --block x,1011,0011 y,1211,0011 z,1112,0011 --flip 0
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_cascade --bit x 1 --bit y 1 --block x,1211,0011 --block y,1112,0011 --flip 0
RULE30_PRIME_CASCADE=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_cascade
```

The first example starts with one high compact count input. The first
decision is low. It chooses the low pair (x,y), yielding balances
0, −1, 0, 0. The next decision is high and the periodic count stays
zero. The separate flip selects the high pair (empty,z), yielding
0, 0, 0, 1 and then growth.

The second example uses three tests. The AVX-512 replay found counts
1, 1, 0 on the natural orbit and 1, 0, 1 after the diagnostic. The
three control cells occur at the following fixed locations.

| Test | Tick | Site |
|---:|---:|---:|
| 0 | 13,807 | −7,459 |
| 1 | 191,887 | −105,769 |
| 2 | 1,972,687 | −1,094,479 |

Use `--schedule` to inspect costs without installing or evolving a row.
