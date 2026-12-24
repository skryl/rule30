# Passing a comparison to the next write

Rule 30 compares two counts, then uses that result together with a
**second comparison** to decide whether to toggle a separately encoded
target. Any finite number of stages can follow. Each one receives the
previous answer on its physical input cell. After the program ends a
periodic signal moves the answer and inverts it every five ticks.

Start the register low. Use a comparison of A and B and a write with
counts C, D and target R. The two successive literal results are

```text
q = [A ≤ B]
z = R XOR (q AND [D < C])
```

[Order.transmit and Order.swapped](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderWrite.lean)
cover all nonnegative counts and both values of R. Swap unequal A and B.
The first answer changes, but the deadline, the high neighbour and
**every remaining command site** agree at the handoff. The second
comparison determines whether the differing bit changes the next write.
The target R is encoded in the second pulse setting. Only the initial
register bit is a separate literal input at time zero.

## How the receiver works

Measure ray j at physical site j−t and tick t. Each ray updates from
itself and the two rays immediately west. At a stage entrance, rays
1 and 2 relative to the receiver hold q and 1. Rays 3 and 4 are arbitrary.
The pair on rays −1 and 0 drives them. Encode each pair as a digit from
0 through 3, in binary, western bit first.

A stage carries arbitrary counts A and B and two bits P and F. Give
the stage 2(A+B+1) slots of eight ticks each. Count slots from zero.
The compiler writes a pulse at each of two independently calculated
slots, without evaluating A ≤ B or the incoming bit.

| Slot | Setting 0 | Setting 1 |
|---|---|---|
| 2A, controlled by P | 00230000 | 00213000 |
| 2B+1, controlled by F | 00113000 | 00111300 |
| All others | 00000000 | 00000000 |

If A ≤ B, the first pulse clears the receiver and the second loads
NOT F. Otherwise the earlier odd pulse transfers (NOT q) XOR F and
the even pulse changes it to q XOR P XOR F. Every stage ends with
the four rays holding 0, 0, answer, 1. The next receiver is two rays
farther east. Setting P = F = 0 and starting low gives a comparison.
Setting P = 1 and F = NOT R gives the controlled write.

[Order.leftFirst through Order.leftLast](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrder.lean)
check the local gates. [Order.progress and Order.finish](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderSlots.lean)
prove the slot invariant for arbitrary delays.

## One autonomous orbit

The encoder works from the last stage backwards. Shift the required
western command tape by two sites, then invert Rule 30 with the two
prescribed command bits for each tick. [Order.restored](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderTape.lean)
proves the whole remaining half-row is correct after each move.
[Order.prefixRun and Order.current](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderRun.lean)
iterate that invariant. After k stages taking T ticks in total,
the register is at physical site 2k+1−T and the next site is high.
There are no interventions.

The terminal receiver uses a fourteen-site lead 0x2a7c, followed by
period 0x7a6. Read each block low bit first towards the west.
[Order.repeatBit and Order.endless](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderTail.lean)
give the continuing five-tick operation. It moves three physical sites
west, inverts the bit, and restores the lead and wall. Thus even or odd
cycles carry opposite encodings of the same answer for unbounded time.

[Order.programWall](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderInverse.lean)
bounds the initial western patch. Each inverse tick needs at most
fifteen more sites. For k program stages lasting T ticks, append
2(k+4T) modulo 7 identity stages of 32 ticks each. This aligns the
same period-fourteen exterior for every program. If N includes the
padding, all sites −i with i ≥ 14+15N start on that fixed wall.
Sites east of 2 are blank. [Order.west and Order.finalBit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderWall.lean)
give the fixed phase and the literal output on every subsequent cycle.

## Replay and limits

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order.py)
samples every command pair, the register, the leading 42 sites of each
remaining tape and 200 terminal cycles in the example. With the native
AVX-512 runner, A,B = 74,53 gave 0,1,1. Swapping them gave 1,0,0.
Both reached the terminal operation at tick 5840. These finite replays
cross-check the proofs.

This receiver carries one bit through a finite sequence of independently
specified comparisons. It consumes the count encodings once. The terminal
cycle preserves that one bit but supplies no new comparisons. Generating
the next counts from prior writes and recovering unbounded stored data
are still open.
