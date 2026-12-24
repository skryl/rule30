# A two-way switch with an independently writable third bit

A 17-cell patch between two blank backgrounds routes a data bit,
uses the result to update a third independent bit, then uses three
successive results to control the same downstream memory cell.
**All eight three-operation programs of clear and invert run.**
Every 16 ticks the circuit performs the same program again.

## A nine-cell switch

Start with the following integer, low bit at site zero. Every other
site is zero. Only sites 3 and 8 vary.

```text
0x73 + 8 Q + 256 R
```

Track ray j at physical site j−t on tick t. To find where R first
matters, compare the two histories with Q fixed and opposite R.
The leftmost disagreement starts on ray 8. If Q is high it stays
there forever. If Q is low it leaves ray 8 on tick three and
reaches ray 29 on tick 33. It then stays on 29 forever.

At tick 36 and every eight ticks afterward, the readings are

| Q | R | Ray 3 | Ray 8, A | Ray 29, B |
|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 0 | 1 |
| 1 | 0 | 1 | 0 | 0 |
| 1 | 1 | 1 | 1 | 0 |

The selected output holds R and the other is zero. Three ticks
later ray 29 holds R for either selection. At the next eight-tick
boundary the two routed outputs return.

[Physical packing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankFork.lean) ·
[Persistence](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkMemory.lean) ·
[Early loss](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkPins.lean) ·
[Exact addresses](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkLocation.lean) ·
[Periodic routing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkRoute.lean)

## The third bit

Add two fixed highs at sites 10 and 13 and one free pin S at site 16.

```text
0x2473 + 8 Q + 256 R + 65536 S
```

By tick 36 the entire half-line through ray 29 agrees with the
shorter program. All earlier products A = Q AND R and
B = (NOT Q) AND R remain available. The first difference between
the two choices of S settles permanently on ray 400. Its exact
first arrival changes with the other two inputs.

| Q | R | First tick on 400 |
|---|---|---:|
| 0 | 0 | 519 |
| 0 | 1 | 507 |
| 1 | 0 | 506 |
| 1 | 1 | 484 |

[Preparation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTriple.lean) ·
[Exact arrival and persistence](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleClock.lean)

## One recurring operation

Add 16k ticks to every date below for any nonnegative k.

| Tick | Physical result |
|---:|---|
| 332 | Rays 8 and 29 contain A and B |
| 335 | Ray 29 contains R |
| 337 | Ray 29 contains B again |
| 338 | Rays 30, 31, 32 contain 1, NOT B, NOT R |
| 339 | Ordinary Rule 30 writes B AND R = B on ray 32 |
| 522 | The bit reaches ray 398. Ray 399 is zero and ray 400 holds S |
| 523 | Ray 400 holds S XOR B |
| 524 | Ray 400 holds S XOR B XOR Q |
| 525 | Ray 400 holds S XOR A |
| 526 | Ray 400 holds S XOR B again |

The 183-tick path from 32 to 398 moves one physical cell to the
right per tick. Its accumulated XOR mask is zero on all eight
initial rows. A separate sensitivity theorem allows changing the
launch bit and anything farther west while keeping the eastern
suffix fixed. The guard and old target stay unchanged, and the
receiver uses the changed launch bit. Ordinary runs have no edits.

With Q low the first update adds R modulo two to S, and the
third result restores S. With Q high the first leaves S alone,
and the third adds R. Each intervening step reads the current
target value.

[Local operands](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleSend.lean) ·
[Physical flight](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFlight.lean) ·
[Four successive writes](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleWrite.lean)

## The results are the next commands

The three bits on ray 400 at ticks 523, 524 and 525 each drive one
operation on ray 403, producing outputs at 525, 526 and 527.
Zero clears the old bit. One inverts it. Each operation uses the
previous answer, and each stage realizes all four combinations
of command and old value over the eight inputs.

To request commands a, b, c in order, choose

```text
Q = a XOR b
R = a XOR c
S = a XOR ((NOT Q) AND R)
```

This assignment is bijective. The initial latch at tick 524 is
S AND (NOT A), so it is fixed by the chosen program. The first
and third answers are R AND (Q = S) and S AND (Q XOR R).

[Updates on the live latch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleActions.lean) ·
[Compiler and output proof](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleCommands.lean)

The entire schedule above is proved in Lean. The
[independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork.py)
checks raw light cones, every flight step, exact first arrivals,
the latch sequence and several repeats. The circuit has finite
periodic control. An unbounded program still needs to choose new
instructions and reach new storage while retaining prior results.

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleCommands
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork
```
