# A computed comparison loads a chosen rank of an unbounded register

Pick a rank n and any n lower bits W independently of the counts A
and B. A [remote comparison](PrimeSwitchStripCompareOrderBridge.md)
loads Q = [A ≤ B] into rank n. All lower bits have their requested
literal values at that instant. Swapping unequal A,B leaves the
western preparation and timing unchanged, yet reverses the bit at
that rank **on every subsequent tick**.

This register keeps generating higher ranks. Every higher rank
performs physical writes on the same Rule 30 orbit, with both
outcomes on both old targets while the entire region below the
selected rank agrees. The visits witnessing this property can
depend on the orbit.

## A native example

Ray j denotes physical site j−t at tick t. The receiver uses a
period-28 western carrier and zeros to the east. The first measured
ranks are rays 30 and 118. The two comparison runs use the same
receiver with no lower input bits.

| A | B | Ray 30 at tick 2331 | Ray 30 at 10260 | Ray 118 at 10260 | Ray 118 at 10261 |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 0 | 1 | 0 | 0 |
| 1 | 2 | 1 | 0 | 0 | 1 |

At tick 10260 the second target is zero in both runs. The two
physical decisions differ. Sampling again 4, 8 and 12 ticks later
gives all four combinations of control and old target on each run.
These particular addresses and dates are finite replay results.

A second experiment sends [one deep pin](PrimeSwitchStripCompareOrderBridgeDeep.md)
to ray 118. The literal pin lies at site 78 on this translated
layout. At tick 105 ray 30 contains the requested W and ray 118 the
pin value E. At 106 ray 118 reads E XOR W, for all four inputs.
Changing only the pin complements the entire later trace on ray 118.

## The infinite statements

* [Bank.noReturn](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBank.lean)
  starts with a discrepancy at ray 1 of the carrier. A pair of
  repeated temporal traces would propagate backwards to identify
  this discrepancy with the undisturbed background. The standard
  clock search therefore still terminates within 4^p cells for a
  period p divisible by four.
* [Bank.clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRank.lean)
  finds the tap for rank i with half-period P = 4·2^i. After setup
  the earlier prefix returns in P ticks and that bit complements.
  Its immediate western neighbour stays zero.
* [Bank.set](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankDial.lean)
  chooses W one tap at a time, advancing only by multiples of four.
  [Bank.load](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankLoad.lean)
  places this prefix beside the incoming Q. Reversing the common
  two-site history leaves a fixed carrier beyond the finite patch.
  [Bank.loadedComparison, Bank.opposite and Bank.onePin](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource.lean)
  connect both sources to the same interface.
* [Bank.update, Bank.readEach and Bank.select](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRun.lean)
  track the actual gates. At the chosen ray k each tick replaces Q
  by Q XOR the bit at k−2. Ray k+1 remains high. At the next tick
  k+2 contains NOT Q. One tick later the new value at k+3 is
  Q AND the complement of its preceding value. The comparison bit
  is read immediately and indefinitely.
* [Bank.different](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSense.lean)
  shows that any two distinct lower words cause different update
  sequences within k ticks. Two adjacent rays suffice to recover
  one more western ray per tick of history. As a result every
  farther adjacent pair must distinguish opposite comparison values
  in bounded time, even with arbitrary unrelated eastern data.
* [Bank.known and Bank.deeper](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankBeyond.lean)
  identify the loaded rank in the actual continuing hierarchy.
  [Bank.gate and Bank.everyRank](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankControl.lean)
  prove a recurring four-visit test at every higher rank m.
  For arbitrarily late starts, choose a visit u. The four dates are
  u, u+P, u+H and u+P+H, where P = 4·2^n and H = 4·2^m.
  Throughout the four dates all rays before k match. For a fixed
  sign at these visits the higher update is R XOR Q XOR sign,
  with all four values of (Q,R) present.

The last assertion concerns four observations on one orbit. Other
intermediate rays may vary with Q. It gives no independent program
selector for an arbitrary later visit. The finite compiler can choose
n and W, but a higher rank cannot feed a lower ray back through this
orientation. A second independently operated unbounded register
and a general branch on its contents remain open.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank.py)
searches a 128-site reference prefix by default, then checks full
physical light cones. The Lean clock bounds are far larger.
