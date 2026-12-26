# Four arbitrary orders in a recurring two-bit program

[Loop.forever](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveLoop.lean)
proves that **every four-letter program over all eight triangular
two-bit permutations runs cyclically on one Rule 30 orbit**. The
initializer uses up to 29 controller cells and two independent data
cells. It has no time parameter. Zero exteriors suffice.

In the frame moving east at unit speed, let g occupy site o and f
occupy o+1. The controller starts at o+2. Choose four triples
(v,w,z) freely. Every 16 ticks the next triple acts on the current
pair by

    f' = f XOR v
    g' = g XOR (f AND w) XOR z

Order matters. Flipping f before a controlled XOR into g changes
the result of that XOR. The eight actions form the dihedral group
of order eight. All controller rays return after 64 ticks, so the
next pass uses the previous result. Every instruction also drives
a physical western gate. On the next tick the cell y at o−1
becomes y XOR (g' OR f'). When f' is low this copies g' by XOR.
When f' is high it complements y independently of g'. The whole
western input was free at launch.

An [eight-instruction variant](BANK_VOTE_EAST_RULER_PROGRAM_DRIVE_BYTE.md)
uses two noncommuting commands per position and at most 437 control cells.

## Finding and checking the controllers

The [search](coupler_stripe_select_bank_vote_east_ruler_program_drive_loop.py)
starts at the rightmost high and extends a pair of 64-tick traces
one site west at a time. The new bit toggles by the OR of the two
eastern traces. A periodic extension exists exactly for even OR
weight. Both starting polarities are then legal. Breadth-first
search keeps one shortest seed per trace pair and collects all
4,096 program words.

The [packed proof](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveLoopLane.lean)
isolates 256 lanes using masks after each shift. The Lean kernel
[checks](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveLoopCode.lean)
all four input pairs at each phase, including the return to phase
zero. [Projection](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveLoopStep.lean)
and [compilation](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveLoopProgram.lean)
supply the physical theorem for arbitrary programs.

A separate [octet](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveOctet.lean)
realizes any eight chosen binary orders in 26 controller cells.
Every six ticks it writes f' = f XOR opcode followed logically by
g' = g XOR f'. That certificate covers eight steps. It does not
require or establish a return of the controller.

## Two ways to use a newly computed value

The [17-site switch](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveBoard.lean)
returns every 32 ticks in a new state. Its actual CNOT handoffs
supply a,b,c. The next state is

    a' = NOT a
    b' = b XOR a
    c' = c XOR ((a = mode) AND NOT b)

The next transfer after delivering c fires immediately exactly
when c' is high. With a=b=0, changing mode edits only site 6
and changing c edits only site 0.

The [26-site dual accumulator](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveDual.lean)
returns every 128 ticks. Both accumulators occupy literal input
sites. It has the same address update and computes

    c' = c XOR (NOT a AND NOT b)
    d' = d XOR NOT c'

At ticks 18 and 20 the path reads a and b. At tick
24+a+2(NOT b) it reaches d, with physical guard NOT c'.
At **fixed tick 51** adjacent sites contain d' and NOT c'.
The western cell e therefore becomes e XOR (d OR NOT c')
at tick 52. This read does not require decoding a delay.

[Dual.programmable and Dual.unbounded](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveDualBank.lean)
add two independent sites f,g west of e. At the next return they
undergo the eight actions above and e becomes e XOR u. All
sixteen joint choices of u,v,w,z occur by varying a,b,c,d,e
independently of f,g. The controller determines subsequent
orders and returns after eight rounds.

These are finite-state controllers with indefinitely many uses.
The [growing scan](BANK_VOTE_EAST_RULER_PROGRAM.md) still needs
a way for a computed value to choose an arbitrary subsequent
high register and reuse the rest. No halt detector or complexity
lower bound follows from this finite instruction set.

## Replay

From the repository root with orbit_fast built, run

```sh
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_loop --search
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler_program_drive
```

The native loop replay uses separate light cones in one row.
It covers two passes of each cyclic program and all four data
pairs. The Lean recurrence proves the unrestricted time statement.
