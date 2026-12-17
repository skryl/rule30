# An instruction every five ticks

Every nonempty finite Rule 30 seed on blank tails executes all finite
binary scripts in the following precise sense. A bit of the script
selects the linear part of a two-cell reversible gate. Each bit runs at
a **different receiver**. The clock beats assigned to those receivers
may be arbitrary, including consecutive beats. Each script recurs
periodically. Choosing the starting phase gives a finite initial row for
that script, with no intervention during execution.

There is also a result for **two consecutive instructions at one
receiver**. Every sufficiently far pair on the same orbit executes each
of the 64 ordered pairs of full instructions on all four initial
two-bit values. The two instructions share data. Their occurrence can
be combined with an arbitrary finite script farther out.

## Reading and executing

Use right-moving coordinates. Ray j reads physical cell j+t at tick t.
A beat lasts five ticks. At its start put B at j and A at j+1. The next
ten cells to their right choose an instruction with three bits a, b, c.
The exact update is

    A′ = A XOR a
    B′ = B XOR (if A then c else b)
       = B XOR b XOR (A AND s)
    s  = b XOR c

The selector s distinguishes an unconditional update from a controlled
XOR. More precisely, two inputs to the same instruction have output
differences

    ΔA′ = ΔA
    ΔB′ = ΔB XOR (s AND ΔA).

These differences characterize the gates. Actual execution uses just
one row. At the next beat, the same two cells in the moving frame
supply the new A and B. The ten nearby program cells have evolved by
the same rule. There is no instruction input from an observer.

## An unbounded supply of programmable selectors

After one more tick the selector for the accumulated instruction gains
XOR with the complement of the first adjacent program cell, ray j+2.
Thus at five ticks s is the XOR of five complemented readings of this
ray. Changing that one initial cell while keeping all cells to its
right fixed complements every one of the five readings. It switches
the selector, independently of all cells on the data side.

Take the [carry rays](../front/README.md) r₀, r₁, … of the original seed
with base delay one. A shift by 2ⁱ **beats** equals five shifts by 2ⁱ
ticks. This odd multiple complements ray rᵢ and preserves all cells
strictly to its right, at any future time. In particular it switches
the selector of the instruction acting on the pair starting at
rᵢ−2 at any specified future beat.

To encode n commands, choose a delay dᵢ for each receiver. Start at
beat zero. For i from 0 through n−1, test the selector at the current
starting beat plus dᵢ. If it is wrong, advance the starting beat by 2ⁱ.
The change preserves every earlier decision. The resulting phase m
is below 2ⁿ. The **whole** script repeats with period 2ⁿ beats.
Equivalently, take the shifted row at tick 5m as the new finite seed.
The starting phase is computed before execution. Arbitrary initial
segments of the carry rays may be skipped, leaving all cells on their
right unchanged. Each instruction request may also be replaced by a
raw bit request at its address.

For example, start at a single live cell on an otherwise blank line.
Its first ten rays are −1, −3, −4, −6, −7, −9, −15, −16, −24 and −25.
With delay dᵢ = i the selector program `0101110101` starts at beat 227
(tick 1,135) and recurs 1,024 beats later.

## Two consecutive full instructions

The first 6,144 cells behind a moving left edge synchronize with one
16-phase strip, up to phase, regardless of the initial right half-line.
A predecessor that is ever 1 forces the next cell. The four exceptional
offsets 3, 8, 29 and 400 admit either bit by a phase shift preserving
the entire earlier prefix. This gives an inductive bound of 98,304
ticks. The kernel verifies the cycle and these phase shifts.

During crossing, a pair of right-moving rays advances two positions
per tick in that strip. If its offset is i at phase p then i−2p modulo
32 stays fixed. A second kernel check examines all 32 classes for the
256 combinations of two initial data bits and two full instructions.
The packed calculation extracts a 22-cell cone for each witnessed
combination. The corresponding physical instructions act as the specified
maps on **every** two-bit input to that cone.

Consequently every pair starting at j at least 196,608 places before
the original left edge exhibits all 256 combinations during crossing.
These observations initially have arbitrary clock phase. With a finite
right tail of zeros, a power-of-two delay preserves any such cone.
Multiples of this delay can align the occurrence to the five-tick clock
and repeat it indefinitely. Higher carry rays then allow any additional
script to run alongside the two instructions.

## What remains open

Programming a selector leaves the two affine offsets a and b supplied by
the orbit. Successive script bits address different pairs, and arbitrary
long sequences of full instructions at one address have not been proved.
The results do not give a general way to choose the next address from a
computed result or preserve a logical tape through unbounded rewriting.
The proof that every finite script occurs on one orbit uses a selectable
starting phase. It supplies no universal interpreter or halting theorem.

## Verification

The Lean entry point is [TransitInstructionProgram](../../../Rule30/TransitInstructionProgram.lean).
The main results are `Rule30.Transit.Sync.synchronized` and, under
`Rule30.Transit.Instruction`, `execute`, `decode.local`, `clock`,
`complete`, `Op.linear`, `flags.change`, `script`, `together` and `programs`.

    make orbit_fast
    python3 -m research transit_instruction
    python3 -m unittest discover -s tests -p 'test_transit_instruction.py'

The native replay checks all 32 crossing classes on adjacent rays of
one single-cell seed, including the actual two-step results. A second
run checks the script orbit. The tests cover all 4,096 twelve-cell
cones for one beat and all 1,024 ten-bit scripts for three timing
choices. The infinite statements use the Lean inductions.
