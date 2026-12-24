# Two delayed operands on a growing word

Two independently writable initial cells supply five simultaneous
results after an arbitrarily long countdown. The next movement uses
a three-way decision. On returning to the `00` control state, the head
position encodes a NAND and the head tests one of the two inputs again.
This runs on the [interior word](PrimeSwitchStrip.md), so the same
orbit also has unbounded active width and indefinite control operations.

## Installation

For any `k ≥ 0`, use the [count launch](PrimeSwitchStrip.md#loading-the-count-on-the-growing-orbit)
with `m = 2k+2`. Use `b` as its pin and prefix the payload with
`q10001000000101000000000`. The remaining payload can be any finite
bit string. The two operands occupy sites `24k+46` and `24k+49`.
No other preparation depends on their values. Both exterior periods
remain the same across the whole family.

The count starts at `n = 6k+7` at tick 4. It reaches zero at tick
`4+2n`. Nine ticks later, at `T = 12k+27`, the raw physical sites
from `T` to `T+6` have the following values.

| b | q | Seven raw cells | Ticks until the next move | Second read | New head site |
|---|---|---|---:|---|---|
| 0 | 0 | `0010111` | 4 | T+11 | T+4 |
| 0 | 1 | `0111010` | 7 | T+7 | T+4 |
| 1 | 0 | `0010110` | 4 | T+11 | T+4 |
| 1 | 1 | `0011101` | 8 | T+8 | T+2 |

The cells at offsets 1, 3, 4, 5 and 6 are respectively
`q AND NOT b`, `q`, `q IMPLIES b`, `q NAND b` and `q XNOR b`.
When offset 3 is zero the next advance takes four ticks. Otherwise
offset 4 selects eight ticks for high or seven for low.

At the indicated second read the active word starts `00 0b`. The
original `b` now selects a two-tick or six-tick wait before another
move. The west boundary has advanced by two or three pairs since
zero. The extra pair agrees with the NAND read at `T+5`. The proof
tracks normal evolution throughout. It does not show that forcing that
one cell in isolation would selectively change the boundary position.

## Proof and replay

* [Strip.forward_take and body_take](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripWindow.lean)
  bound which initial bits can affect each computed prefix.
* [Pins.stable and table](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripPins.lean)
  give the 12-bit invariant through all counts and the seven output
  cells. [Pins.gates, moves and branch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripDispatch.lean)
  put them at explicit physical sites and give the exact first move.
* [Pins.plateau and seen](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripRecall.lean)
  track 24 bits for the later read. After two increments of `k`,
  increasing `k` leaves this projection invariant.
  [Pins.returned and reuse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripReadback.lean)
  prove the return, the second delay, reversibility and indefinite
  recurrence on this orbit.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_pins 64
```

[AVX-512 replay](bobbin_logic_return_tail_prime_epoch_switch_strip_pins.py)
checked all four input settings at tick 795, all intervening rows
through the second advance, and recovery of the entire initial word.
The Lean induction covers arbitrary `k` and arbitrary remaining data.

The two operands and count are supplied initially. The table gives
a late decision and a further read of one operand. A repeated source
of such operations on independently chosen, changing registers remains
open. There is no general program or halting construction here.
