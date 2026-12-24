# Consecutive nonlinear writes at unbounded register addresses

An autonomous [bank](PrimeSwitchStripCompareOrderBridgeBank.md)
orbit has a nonlinear write at every triple of consecutive register
ranks. A register written at one stage is a control at the next
stage. All eight assignments of the two controls and old target occur
in every eight consecutive samples of each stage.

For one actual orbit, take three successive taps A, B and C. Some
pair of constants a, b and a fixed sign give the operation

```text
C at the next tick = C XOR sign XOR ((A = a) AND (B = b))
```

The sign permits a complemented output. The operation is a
Toffoli truth table with these polarities. The inputs here are
values reached along an orbit. The theorem describes the update
of C alone. A and B continue evolving.

## One raw replay

Take Q = 1 on ray 30 and the result of 1 ≤ 2 on ray 118 at tick
2331. At 3977 ray 118 toggles. Compare the stretch beginning
there to the stretch beginning eight ticks later. In these two
stretches the whole prefix through ray 117 agrees indefinitely.
The value on 118 is always opposite.

By tick 432835 the test on ray 214124 is C XOR (A AND NOT B).
Here A, B and C name the raw values at rays 30, 118 and 214124.
Ray j means physical cell j−t at tick t.

| Tick | A | B | C | New C |
|---:|---:|---:|---:|---:|
| 432835 | 1 | 0 | 1 | 0 |
| 432839 | 0 | 1 | 0 | 0 |
| 432843 | 1 | 1 | 1 | 1 |
| 432847 | 0 | 0 | 1 | 1 |
| 432851 | 1 | 0 | 0 | 1 |
| 432855 | 0 | 1 | 1 | 1 |
| 432859 | 1 | 1 | 0 | 0 |
| 432863 | 0 | 0 | 0 | 0 |

At 432835 and 432843, A and old C agree. The opposite B values
lead to opposite writes. These dates and the numerical third
address come from finite light-cone replay. The proof below
establishes such observations at every rank without needing to
evaluate the enormous general search bounds.

## Infinite statements

1. [Trio.readyAt](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrio.lean)
   uses the successive taps of the actual row. Their half-periods
   are P, 2P and 4P for P = 4·2^m. Earlier rays repeat at a tap's
   half-period, while the tap itself complements.
2. [Trio.witness](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOdd.lean)
   looks at the 4P decisions updating C. Because C complements,
   the decisions have odd parity. Grouping these ticks by offset
   modulo P yields a quartet with odd parity.
3. [Trio.permanent](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioTruth.lean)
   proves that the four control pairs label that quartet. Three
   decisions are identical and the fourth is exceptional. At this
   offset, sampled every P ticks, the very same truth table applies
   forever. [Trio.identified](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioCube.lean)
   adds the old target and covers all eight triples in every eight
   samples. Every earlier ray west of A agrees throughout.
4. [Trio.reaches](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioTransmit.lean)
   compares two stretches whose time offset is 2P or 6P. Either
   old target can be held equal at the decisive contact. The entire
   prefix west of B agrees and B remains complementary from the
   earlier settled time.
5. [Trio.finds](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioMark.lean)
   and [Trio.launched](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioStrike.lean)
   select a visit within 4P ticks of each starting threshold.
   The dates strictly increase, allowing at least one tick per
   intervening ray after the preceding write. The search only
   identifies observations of the existing trajectory.
6. [Trio.step](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioLink.lean)
   links each selected write to the next. The first target B
   toggles in both stretches. Its new values stay opposite until
   one stretch toggles C and the other holds C. The old C values
   agree. [Trio.entry](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioEntry.lean)
   permits a first operation at 118 chosen by a computed comparison.
   [Trio.forever, Trio.counts and Trio.independent](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOrbit.lean)
   assemble the infinite series, including the four independent
   initializations from the [two-register relay](PrimeSwitchStripCompareOrderBridgeBankRelay.md).

The series is on a single history. Each link compares two stretches
of that history and may use a different time offset. Intermediate
rays between B and C may vary. The observation does not isolate
the effect of intervening on B alone. Higher addresses, phases and
control polarities can depend on the orbit. There is no free choice
of gate order or a demonstrated return path from higher registers.
These remain obstacles to a universal program construction.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOrbit
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_trio
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_trio
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_trio.py)
checks both earlier writes, the two later controls and every
eight-sample window of the next sixteen visits. It uses the tighter
finite time bound of the relay experiment. The test also checks
the phase selector on all 32,768 odd-parity sixteen-bit words.
