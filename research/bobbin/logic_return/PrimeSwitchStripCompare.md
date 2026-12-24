# Comparing two unbounded positions at a single cell

One literal bit selects **equality** or **strict order** of two
independent unary counts. A fixed reader at site 4 waits for a code
and takes the next bit as the answer. Five ticks later, site 10
clears, copies or negates a separate data bit according to the order.
Both outputs arise in ordinary Rule 30.

## Two separate inputs

Start with a period-four row with highs at sites congruent to 2 modulo 4.
Choose any natural numbers `a,b`, bits `S,D` and finite word `v`.
Make these two changes.

| First site | Replacement |
|---|---|
| −9 − 48a | `000010111 S 11` |
| 3 + 24b | `000010111 D 1` then `v` and zeros forever |

The initial split is always at site 3. Everything before it depends only
on `a,S`. Everything from it onward depends only on `b,D,v`.
In particular, no comparison or minimum is needed to encode the row.
[Compare.independentWest, independentEast and layout](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompare.lean)
identify this as an instance of the [two-register wire](PrimeSwitchStripWire.md).

Every eight ticks the western signal moves eight sites right, the
eastern register moves four sites left, and `D` toggles. Either
signal can reach the reading window first. Simultaneous arrival
makes a third local configuration.

## Simultaneous subtraction

After each 48 ticks, provided both counts were positive, both
decrease by one. The receiver flips six times, so the pins return
to their original values. The payload gains 72 sites. At tick
`48m` the row agrees with a fresh input for `a−m,b−m` and this
expanded payload from site `−48(a−m)` onward. This includes the
entire future cone needed for the answer and the transfer.

[Compare.cancel and residual](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareSubtract.lean)
prove this for every `m ≤ min(a,b)` and give the residual pair
`max(a−b,0), max(b−a,0)` at the encounter. The sites west of the
surviving interval can contain debris. No cleanup is assumed.

## A reader that needs no operand or deadline

At ticks `8k+2, 8k+3, 8k+4` read site 4. While the first two bits
are `01`, wait another round. Otherwise keep the third bit and ignore
subsequent rounds.

| Condition | First two | Third | Site 10 five ticks later |
|---|---|---|---|
| Waiting | 01 | 1 | — |
| a < b | 00 | S | 0 |
| a = b | 10 | NOT S | D |
| a > b | 11 | 0 | NOT D |

Thus `S=0` gives equality and `S=1` gives strict order. The answer
appears at tick `48 min(a,b) + 4`. This time follows from the proof.
The reader never computes it. The reader uses an eight-phase clock
and finite state, with no intervention in the orbit.

* [Compare.previewAt](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareWindow.lean)
  gives the nine-site window at every round through the encounter.
* [Compare.waiting and arrived](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareSample.lean)
  derive the three physical samples from that window.
  [Compare.exactLatch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLatch.lean)
  proves acceptance if and only if the selected relation holds,
  even with arbitrarily many later samples.
* [Compare.heldData and route](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareStorage.lean)
  give the receiver and the four sites feeding the next operation.
  [Compare.kept, conditional and outputs](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareTransfer.lean)
  prove the transfer, its timing and retention of the payload.

At round `k = 6 min(a,b)`, the receiver has performed an even number of
flips. The four sites 8 through 11 one round later are `S110`, `!S0D0`
or `!D1D0` in the three cases. One ordinary Rule 30 tick computes the
last column from sites 9 through 11. The transfer and the answer
share the same arrival geometry. The observer supplies no control
signal.

At this later round, the eastern storage word has grown by `12(k+1)`
sites. For fixed pins and counts its contents still distinguish every
initial word of a given length. Nothing here reloads two fresh counts,
uses the observed answer as a new instruction, or proves repeated
access to that storage. A self-sustaining counter machine remains open.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare 63 63
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare.py)
takes samples from full physical light cones. It passes only the one-site
stream to the reader, then checks both the conditional output and
the growing register against a separate word calculation. It also
checks the entire surviving interval at each subtraction. With
`a=b=63`, all four pin settings reached their answers at tick 3,028
in AVX-512 replay. The storage word reached 4,555 sites at tick 3,032.
[Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare.py)
cover zero counts, all three orders, both control bits and later readings.
