# A borrow can continue beyond every finite observation depth

[The Lean theorem](../../../Rule30/DoubleTapeCascadeInfinite.lean)
`Direction.Cascade.infinite.run` constructs a single Rule 30 input for
a natural number b and a command bit q. The left background has a
fixed period of 4,064 cells. The right background is all zeros.
The finite patch has at most `4306 + 4064·width(b)` cells, with
`width(b)` the minimum nonempty base-four length. The two command
choices differ only at site 0.

The encoder takes no observation horizon. For **every** k at least
the operand width, read the first k pairs in the [eight-tick
cascade](../cascade/README.md) on this same orbit. Let C be their
closing value and r the physical cell at tick 8k, site −8k. Then

```
opening = b
r = q AND [b=0]
C + q = b + 4^k · r
```

For example, opening with 256 and issuing the command gives 255 at
every sufficient depth. Opening with zero gives an unbounded string
of threes while the raw borrow continues to travel left. Holding zero
sends no borrow. The observation of each digit is staggered as before.

[Train.intervene](../../../Rule30/DoubleTapeCascadeSwitch.lean) applies to
every finite prefix. In particular, force the command at an arbitrarily
late all-zero stage and it controls every subsequent digit and every
later terminal bit. This works after the command has traveled well
beyond the finite input patch.

## How the same left background serves every operand

1. Start with the zero-digit word 4882. Given a block w, find the
   16-cell predecessor v immediately below it such that after eight
   ticks v becomes w. Left permutivity determines v one bit at a time.
2. After fourteen blocks this recurrence enters a 254-block cycle.
   The [packed certificate](../../../Rule30/DoubleTapeCascadeEther.lean)
   includes the cycle's first block again at its lower end. Its
   eight-tick evolution proves that the entire lower profile supplies
   a fresh zero block at each handoff.
3. To prepend one desired digit, invert the eight-tick evolution of a
   finite interval. The key issue is the lower boundary of that
   interval. In a target row, the three-bit word 010 forces the low
   predecessor bit to one. The neighboring OR gate then blocks any
   disagreement from above. The [synchronization proof](../../../Rule30/DoubleTapeCascadeSync.lean)
   locates one such triple in each of eight phases of the periodic
   background, inside a common 288-cell interval. Backward agreement
   there makes the finite inverse splice exact.
4. Repeat once per input digit. Each prepend enlarges the guaranteed
   patch bound by one period, preserving the same background phase.

This is one operation on an unbounded digit stream. The moving signal
does not supply a stationary halt detector or restore the closed
digits as inputs for another instruction.

## Reproduction

```sh
lake build Rule30.DoubleTapeCascadeInfinite
python3 -B -m unittest discover -s tests -p 'test_double_tape_infinite.py'
python3 -m research double_tape_infinite 256 --depth 8 64 1024
```

The Python checker generates the periodic profile from the inverse
recurrence. The command compiles one row before sampling the requested
depths. The tests also edit the physical cell at tick 5,000 and site
−5,000, then compare later bits through tick 8,000 using a separate
exact light-cone sampler.
