# A recurring nonlinear write at the end of a growing word

The [four-cell encounter](PrimeSwitchStripWire.md) can repeat
indefinitely with all controls restored and the result fed into
the next operation. A 19-cell packet closes after 256 ticks.
The word to its west gains 384 data cells per pass. A two-bit
counter in the packet controls the last cell of this word.

## The row

Use the same period-four west (`0001` ending in a high at site −1)
and blank east. Put the following at site 0.

```
eleven-cell moving register   arbitrary data   T W Q S 111010001 D 0 !E 001
```

The [moving register](PrimeSwitchStripWire.md#a-register-with-no-endpoint)
may have either enable value and either data value. The six named
packet bits vary independently. At each return the west register
has moved 128 sites west. The packet has moved 256 sites east.

## What repeats

Set `A = E AND NOT D`. During each pass, let `i` be the starting
site of the packet. At tick 8 the four cells at `i+11` through
`i+14` contain

```
S XOR E      0      E AND D      (NOT E) AND D
```

At tick 9 the two middle sites contain `S XOR A` and `D`.
At tick 256 the same computed bit `S XOR A` is in the accumulator
slot of the next packet. That value participates in the **next**
carry update. These are ordinary physical sites at the given ticks.

Every pass preserves `E,D,Q` and the thirteen constants. Using the
old values on the right, it writes

```
S' = S XOR A
W' = W XOR (S AND A)
T' = T XOR J
```

The rightmost data bit `B` immediately before the packet becomes
`B XOR K`. The two masks depend on the controls.

| E D | J | K |
|---|---|---|
| 0 0 | 0 | S equals Q |
| 0 1 | S XOR Q | S XOR (if Q then T equals W else T) |
| 1 0 | NOT S OR Q | If Q then NOT W else T |
| 1 1 | 0 | 0 |

With `E=1,D=0,Q=1`, the pair `WS` increments modulo four. Each pass
uses the old high bit `W` to select whether to flip the last data
bit. At every return that same data location, measured from the
east end, already contains the result of the preceding update.

[Rearm.later](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearm.lean)
checks all 64 packet states in the Lean kernel.
[Rearm.collision, decision and repeated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearmCycle.lean)
prove the physical reads, rewrites and feedback for every pass.

## The rest of the word

Let `v` be the old data. Read the 256-tick action in the frame
moving east one site per tick. Start with `v` followed by the old
packet and use zeros beyond it. Each tick, simultaneously XOR each
bit with the OR of its next two eastern neighbors. After 256 ticks
this gives all the old positions of `v`, followed by the revised
packet. The moving western register supplies 384 new positions
before those old positions.

For a fixed initial packet and moving register, the middle word
alone distinguishes every initial data word at a fixed pass number.
The statement includes an empty initial word. After one pass there
are always enough cells for the last-bit operation.

* [Rearm.assembled, retained and together](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearmWord.lean)
  prove the growing interval and information retention.
  [Rearm.step and alive](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearmStep.lean)
  give the self-contained iteration and simultaneous operation of both ends.
* [Rearm.controlled and edge](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearmBit.lean)
  and [Rearm.update, endCell and Panel.counting](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRearmRead.lean)
  prove the per-cell update, the end-bit table and the counter.

The packet has period dividing four passes. Each old data site is
controlled only from its east in this moving frame. The packet never
receives data back from the middle, and the first eleven sites are
also protected. An instruction that depends on an arbitrary stored
word remains open.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_rearm 8
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_rearm.py)
uses ordinary full rows at each return and reads the collision and
decision directly. AVX-512 replay of the default seven data bits
reached 3,079 data cells at tick 2,048. Including the initial state,
the end bit followed `1 0 1 1 1 0 1 1 1`.
[Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_rearm.py)
also check each of the 64 packets with both initial end bits.
