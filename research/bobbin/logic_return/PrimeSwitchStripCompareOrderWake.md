# Repeated gates arbitrarily far behind the moving lead

After a [comparison program](PrimeSwitchStripCompareOrder.md), the
five-tick terminal operation preserves one answer bit by alternating
its polarity. The region it leaves behind also performs recurring
writes at **unbounded distances from that lead**.

Fix any minimum depth d. There is a depth j greater than d, a fixed
delay of p cycles, a phase within a cycle and a length b of at least
two ticks. Arbitrarily late on the same orbit, all of the following
happen at those fixed settings.

* The two dates agree everywhere west of the designated bit. At the
  bit itself their values differ. Both readings of the register have
  the same nominal cycle parity, since p is even.
* For b consecutive ticks the local Rule 30 gate has middle input
  zero. The differing bit enters on the right. Each write computes
  the XOR of that bit with the common western input. The opposite
  results go directly into the next pair of writes.
* At the next tick the common middle input is high. Both results
  become equal at that gate.

The two dates are observations of a single trajectory. Rule 30
performs the writes at each date. It does not compare the dates or
receive any intervention. The claim is about physical access and
reuse of a varying bit. It does not say that the program can choose
an arbitrary stored address or that the observed bit is a desired
logical digit of an encoded tape.

## Locations and proof

Use ray j for physical site j−t at tick t. Suppose the program and
padding finish at tick N after k stages. At cycle m the terminal lead
ends on ray 2k+2m. A witness with phase a starts at tick N+5m+a
on ray 2k+2m+j. The second date is 5p ticks later and 2p rays east,
so the second physical site is 3p sites farther west. Each write
stays on its ray, one physical site west per tick.

1. [Wake.retreat](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderWake.lean)
   inverts a putative p-cycle return one site at a time. A matching
   window of 10p sites determines the preceding bit.
   [Wake.separate and Wake.localAge](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBoundary.lean)
   show that a return through 14·2^(10p)+8p rays would force a
   repeated spatial window at two multiples of fourteen. Pulling
   this equality west would identify a known nonperiodic lead bit
   with the periodic wall. This is impossible.
2. [Wake.front and Wake.range](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLocator.lean)
   track the first difference between the two dates. Its ray number
   stays within a fixed distance of twice the number of five-tick
   cycles. [Wake.holds, Wake.fire and Wake.blocked](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderAction.lean)
   prove that it remains on the same ray precisely when the middle
   bit is zero. Otherwise it moves strictly east.
3. If no two consecutive writes passed the bit, the first difference
   would advance at least one ray every two ticks, too fast for the
   bound. [Wake.twoSteps and Wake.mustMove](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBounds.lean)
   give the consecutive writes and a later mask.
   [Wake.hidden and Wake.deep](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderDepth.lean)
   use two equal prefixes among finitely many even cycles to push
   the pair of writes beyond any prescribed depth.
4. [Wake.recurring](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderRecurring.lean)
   fixes the parameters by finite pigeonhole. The delay p is at
   most 2·2^(d+2) cycles. The [original-orbit theorem Wake.live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderLive.lean)
   places the answer bit and all these recurring gates on the same
   fixed-exterior Rule 30 computation.

The bounds prove existence. They are much larger than the examples.
Neither an efficient locator nor a halt detector follows from them.

## Native cross-check

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_wake
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_wake
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_wake.py)
uses one comparison of 3 and 1 and one write with settings 2, 1, 0.
A second run swaps the first operands. Both begin their terminal
cycles at tick 176. Each trace covers 240 cycles and 512 rays east
of the lead. Here are recurring examples in the first run.

| Delay in cycles | Phase | Depth | Consecutive passes | Occurrences |
|---:|---:|---:|---:|---:|
| 2 | 2 | 18 | 3 | 115 |
| 4 | 3 | 113 | 5 | 46 |
| 8 | 3 | 154 | 2 | 21 |
| 16 | 4 | 243 | 3 | 2 |

The finite replay checks every recorded local input and output. It
does not extrapolate these particular parameter values to infinity.
