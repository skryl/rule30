# A comparison loads a repeating two-bit register

An arbitrary [comparison program](PrimeSwitchStripCompareOrder.md)
passes its result Q to a second register with an independently chosen
target S. Every five ticks the two actual bits update by

```text
Q' = NOT Q
S' = S XOR Q
```

The newly written target becomes the next target. This repeats forever
on ordinary Rule 30. The pair counts modulo four with Q as its low bit.

For example, give the first register a zero and run two instructions,
a comparison of A and B and a write with counts C and D and target zero.
The arriving Q is **[A ≤ B] AND [D < C]**. The first write toggles S
precisely when both comparisons hold. A, B, C and D are independent
nonnegative integers. The program does not evaluate either comparison
during encoding.

## The physical gates

Let N be the total duration of the comparison stages including their
alignment padding and k their number. Ray i means physical site i−t at
tick t. At entrance m the tick is T = N+61+5m and the ray origin is
J = 2k+16+2m. All the ray numbers in this table are offsets from J.

| Tick | Rays | Physical values |
|---|---|---|
| T | 1 and 14 through 17 | Q and 0, NOT Q, S, 1 |
| T+1 | 16 through 18 | (NOT Q) OR S, Q, NOT S |
| T+2 | 18 | S XOR Q |
| T+5 | 3 and 18 | NOT Q and S XOR Q |

At T+1 the nonlinear result becomes the western input for the write
one tick later. At T+5 the origin advances by two rays, so ray 18
is now the target at offset 16. The table specifies the target at
T+2 and T+5 without requiring it to stay constant between them.

[Latch.sites, input, write, forever and cycle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchGate.lean)
prove the local calculation and its repetition.
[Latch.control and live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchOrbit.lean)
locate every operation on the encoded row.

## Independent preparation

The western command compiler ends with 21 further two-bit commands.
Their eastern bits are all low. Their western bits, in time order, are

| Target S | Western bits |
|---|---|
| 0 | 011010001000010001000 |
| 1 | 010010011000110000000 |

These settings depend only on S. The initial register Q before the
program is a single cell. S is encoded by the command tape. Both
become literal cells after the preparation. The 21 commands preserve
the arriving Q. Eight cycles of the five-tick terminal motion finish
the preparation independently of the preexisting eastern contents.

* [Latch.sweep_ok and execute](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatch.lean)
  certify each known prefix. A final high bit determines one extra
  output cell for either value of the unknown next bit.
* [Latch.pulse and again](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchPulse.lean)
  follow the prefix through repeated motion.
  [Latch.load and move](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchData.lean)
  establish the 17-cell invariant for all four initial bit pairs.
* [Latch.continueAt, handoff and arrives](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchTape.lean)
  join this operation to every earlier program.
  [Latch.west](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchOrbit.lean)
  gives the same period-fourteen western wall and
  [Latch.east](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchTape.lean)
  the blank eastern exterior.

## Beyond the two-bit state

[Latch.ongoing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchWake.lean)
shows that the [arbitrarily deep recurring gates](PrimeSwitchStripCompareOrderWake.md)
also occur on this orbit. Their paired dates can always be chosen
with the **same two-bit controller state**, separated by a multiple
of four cycles. Thus the varying data cannot be explained by the
current two-bit phase alone.

The proven register repeats four states. The deeper operations do
not yet return their data to that register. Programming a later
comparison from these generated data remains open.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch
```

With A,B = 3,1 or 1,3 and C,D = 2,1 the [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch.py)
reaches the first entrance at tick 237 on ray origin 22. Both target
choices and both orders visit all four pairs and return after four
cycles. The test checks each intermediate gate through 240 cycles
and finds repeated relays beyond depth 200 in all four examples.
These finite checks complement the infinite statements in Lean.
