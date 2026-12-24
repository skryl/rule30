# A distant memory rewrite selects every later visit

A [two-gate rewrite](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwin.md)
can run on the same initial row as the [recurring switch](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive.md).
The result of the rewrite determines every later address choice.
The distinction between its two values persists indefinitely.

## One initial row

All 16 input assignments share the same periodic western background.
The eastern suffix can be arbitrary, including entirely blank. Only
four literal bits vary on the common preparation. A ray j is physical
position j − t at tick t.

| Tick | Ray | Physical result |
| ---: | ---: | --- |
| 0 | 53204, 53203, 58285, 58284 | A, B, C, D |
| 1 | 53204 | U = NOR(A,B) |
| 3 | 58287 | S = NOR(C,D) |
| 2541 | 58285 through 58287 | B, A, S |
| 2542 | 58287 | B XOR (A OR S) |
| 2544 | 58287 | Q = U AND S |
| 7056 | 58287 | Q again, with the lower controller recovered |

The incoming B,A pair therefore chooses hold, invert, set or clear
on the memory S. Two ticks later the answer Q is stored. From tick
7056 through every subsequent tick the memory is Q XOR a common
clock phase. The clock has no access to the four input values.

## Why the operations fit together

During the first idle interval the two port histories match the
reference orbit. Inverting that pair recovers a large piece of the
reference row at time zero, including the two remote pins. The
extra A,B inputs can thus be inserted in the preparation. They
alter the port as the remote rewrite runs. By tick 7056 the prefix
through the memory agrees exactly with the recurring switch carrying
Q. All future port waveforms then follow by ordinary Rule 30.

The visit length is 2,736,864 ticks. Number visits from zero.
For every n ≥ 1 the bit at the end of the visit is Q when n modulo
four equals 0 or 3, and ¬Q otherwise. A zero chooses 87867 and
a one chooses 229338 as the first differing ray in the final
16-tick comparison from 58287. The first interval is allowed for
startup. The Lean address theorem starts with visit 1.

Every subsequent hold returns the actual selected target bit. Every
subsequent complement changes the address and acts on the outgoing
target. The near bit at 14798 ticks is the complement of its value
at pulse start. The far bit at tick 85534 is overwritten independently
of its old value through a high guard. The choice is sensitive to
the original rewrite forever.

There is a second, global period statement. From the end of visit
zero the entire prefix through 58286 repeats every 5,473,728 ticks.
The next bit, at 58287, **complements** after that shift and returns
after twice as long. These conclusions hold for every intervening
tick and every initial choice of the upper suffix.

The remote rewrite occurs once. The later selections recycle its
answer. This proves neither an arbitrary stream of new decisions nor
a return path from higher data to the same memory.

## Verification

* [installed, west and literal](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMerge.lean#L31) give the common
  clock and the four initial bits.
* [gates and computed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeCone.lean#L46) prove the two gates,
  distant operand read and write.
* [joins and allTicks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeJoin.lean#L20) transfer the answer
  to the recovered clock, even with unrelated upper data.
* [address, contact and retained](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeDrive.lean#L42)
  describe the subsequent physical targets.
* [passive, full and flip](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeOscillator.lean#L26)
  prove the permanent doubling behavior.

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge.py) checks all 16 assignments on
a common finite patch apart from the literal pins. For practical
replay the initial hold lasts 8,000 ticks and the next visit lasts
360,000 ticks. A short hold and the following contact are also
checked. These shorter intervals are numerical tests.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge
```
