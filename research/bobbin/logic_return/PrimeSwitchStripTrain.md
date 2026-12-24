# A moving register that chooses a later write

An enable bit and a data bit enter on **two independently variable
cells**. A moving register flips the data every eight ticks when
enabled. The head counts down the remaining distance. At zero it
reads the accumulated result and either grows the data word by one
cell or holds its width. The whole word is recoverable after the
write, including an arbitrary payload behind the register.

## Encoding

Use the [seven-instruction head](PrimeSwitchStripHead.md). Give it
a count `n ≥ 0`, enable `E`, data `D` and any finite payload. The
initial active word at site 1 is

```
00   (0001 repeated 3(n+3) times)   !E 111100 !D 0010   payload   1
```

West of the word the row alternates with a high at site 0. The east
is blank. The final high delimits the payload. No cell changes by
external action. The two pins at sites `39+12n` and `46+12n` are
active low.

## Crossing the carrier

Each pass consumes three copies of `0001`. The three instructions
change the width by −4, +2 and +2. In eight ticks the head moves
east eight sites. The body gains twelve cells, so its first site
moves **west four sites**. These shifts meet at count zero.

For any body `v`, form `000100010001` followed by `v`. Eight times
simultaneously replace each bit by itself XOR the OR of the next
two bits to the right, using zeros past the end. The resulting word
is the new body. Prepending a copy of `0001` to the old body adds
one unchanged copy to the front of the result. This explains why
the formula applies through an arbitrary number of carrier blocks.

* [Train.actions and clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrain.lean)
  prove the instruction sequence.
  [Train.advance and traverse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainCar.lean)
  prove exact carrier restoration for every continuation.
* [Train.loop and undo](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainLoop.lean)
  prove the count invariant and whole-word recovery.
  [Train.certified](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainCheck.lean)
  justifies the integer window computations checked by the Lean kernel.

## Computing and acting on the bit

Three passes load a register of eleven consecutive cells. Each later
pass preserves ten cells and writes `D' = D XOR E` at offset 9.
Here `D` denotes the current data, including earlier writes.

| Enable | Current data 0 | Current data 1 |
|---|---|---|
| 0 | `00101100101` | `00101101011` |
| 1 | `00001011101` | `00001011111` |

At tick `24+8k` for `0 ≤ k ≤ n` the register starts at
`27+12n−4k`. Its low enable is at offset 2. Offset 9 contains the
initial data XOR the AND of the enable and the parity of `k`.
[Train.load, flip, held and parity](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainBit.lean)
and [Train.migration](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainPhysical.lean)
prove these statements.

Call the final data bit `B`. At tick `31+8n` the head sees the
data prefix `10B`. Two ticks later it has written `00B`.
The next instruction takes `2+B` ticks and adds `B` cells to the
width. At tick `34+8n`, site `32+8n` contains `B` for all four
pin settings and every payload.

* [Train.test and arrival](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRelease.lean)
  give the zero test and the incoming prefix.
* [Train.choice and write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainAction.lean)
  connect the register to the selected instruction and the inverse.
  [Train.reaches](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainPhysical.lean)
  covers the full physical row after the write.
  [Train.output](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainOutput.lean)
  gives the common readout cell during that instruction.

This gives an arbitrarily long sequence of conditional updates on
one moving register. Its initial distance sets the number of passes.
The construction still lacks an autonomous reload with a new count
and a new enable bit. Recovery by the inverse is an off-line test.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_train 63
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_train.py)
compares every instruction boundary with ordinary Rule 30. It also
checks the common readout and recovers the full input. At count 63
and payload `1001011`, AVX-512 replay saw outputs 0, 1, 1, 0 in
binary input order. The decision occurred at tick 537. The selected
write completed at tick 539 or 540.
[Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_train.py)
include both parities and a zero count.
