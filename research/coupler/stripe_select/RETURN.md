# A recovered address chooses a new write

A pair of [addressed writes](README.md) can send **two constant
commands** and still transmit the earlier decision to the write
after them. A [trailing bit](TRAIL.md) of the first write reappears
in a new physical command four ticks after the second write.
The receiver for the next operation is ready at that instant.

One can mix these pairs with ordinary operations in any finite
order. The compact pair takes 132 ticks and 255 cells of prepared
tape. Longer spacings also work. The tape is prepared before the
initial address is chosen. Both exteriors are blank.

## What changes at each step

Use R(t,j) for physical cell j+t. With input b and parameter p,
start with two copies of p as the two operands of the first
block. Its mode bit is NOT p. Whichever operand changes, the
outgoing command reads 1. Let a = p XOR b be its first record
after the write.

The second block has two zeros and forwards the old selected
value. Its output command always reads 0. The table gives moving
indices relative to the second block's origin. Use a bar for NOT.

```text
                       0  1  2  3  4  5  6  7  8  9
second write           0  1  1  1  0  0  0  ā  ā  1
one tick later         1  0
two ticks later        1  1
three ticks later      0  0
four ticks later       0  ā  1
                          └──┘
                        new command
```

At the following ordinary write the new command toggles P if
a = 0 and Q if a = 1. In particular the change of Q equals a,
the literal first record at the earlier write. The result
proceeds directly into the next block without a reader steering
the execution.

## Protecting everything still to run

The four extra ticks move the next address one place east in the
moving frame. Reserve the last zero of the unused tape for
offset 0. The other unused cells lie strictly west of it. The
only influence on those cells from the active block comes
through offsets 0 and 1 over the four ticks. In both cases this
pair traces 01, 10, 11, 00. A passive inverse through these
four ticks therefore works for either input. The last zero is
restored, and offsets 1 and 2 contain a valid address and marker.
Apply the [ordinary passive inverse](CODE.md) for the preceding
two writes. This needs no knowledge of the live address.

## Repetition

Choose p = 1 to preserve the initial decision or p = 0 to invert
it. For k preserving pairs followed by an ordinary write,
one input change exchanges the destinations at tick 132k + 64.
The number of prior pairs is arbitrary. The coordinates vary
with k and the remaining program.

For three pairs and a final pair of zeros, the native forward
replay gives the following raw bits.

| Input | New command at tick 396 | Final seven cells at tick 460 |
| ---: | --- | --- |
| 0 | `01` | `1100011` |
| 1 | `11` | `1111000` |

This is a fixed delay through a prepared sequence. The recovered
value has a prescribed age. No earlier pair is addressed again
at will. Generating new blocks or returning to arbitrary stored
data remains open.

## Verification

* [The four-tick turn](../../../Rule30/CouplerStripeSelectReturnTurn.lean) checks both possible values of the next unknown cell.
* [Common boundary](../../../Rule30/CouplerStripeSelectReturnWall.lean) and [passive restoration](../../../Rule30/CouplerStripeSelectReturnDock.lean) protect the remaining tape.
* [Two writes](../../../Rule30/CouplerStripeSelectReturnSkip.lean) feed [the finite compiler](../../../Rule30/CouplerStripeSelectReturnTape.lean).
* [useAgain](../../../Rule30/CouplerStripeSelectReturnProgram.lean) relates the earlier stored site to the change of Q.
* [distinguish](../../../Rule30/CouplerStripeSelectReturnRepeat.lean) proves the paired-input result after any number of repetitions.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_return --copies 3
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_return
lake build Rule30.CouplerStripeSelectReturnRepeat
```
