# Two fresh inputs at every step of a nonlinear scan

The [left-edge register](../wake/README.md) now supports an unbounded
sequence of signed Toffoli writes. A gate takes a running bit D and
a new pair B,C. Its raw answer becomes D at the next gate. Each pair
can program any of the four operations on one bit, including both
constant writes. Every finite instruction sequence occurs with either
initial bit and any prescribed finite word after the answer.

The writes take place on a single Rule 30 orbit. The timing rule
identifies visits to the gates. It does not suppress other updates.
The scan travels one way through the register, so it leaves open
repeated access to a record after the scan has passed it.

## Two successive inversions

Here a moving address J means ordinary site J−t at tick t. A finite
[seed](../../../Rule30/TransitSweepData.lean) on blank tails has protected
addresses 3, 8, 29, 400 and 87,867, already settled at tick zero.
The answer written at 29 becomes the control at 29 for the write at
87,867. Both gates invert their incoming bit in these two runs.

| Launch | D | B,C | Write at 29 | Next launch | D | B,C | Write at 87,867 |
|---:|---:|:---:|---|---:|---:|:---:|---|
| 26 | 0 | 1,1 | 1 at tick 39 | 47 | 1 | 0,0 | 0 at tick 43,966 |
| 27 | 1 | 1,1 | 0 at tick 40 | 43 | 0 | 0,0 | 1 at tick 43,962 |

Across the first 32 launches every choice of initial D and the two
instructions occurs exactly once. This finite example also has a
Lean check of both gates. A separate general proof gives arbitrarily
long programs and unboundedly many visits.

## The physical gate

Take any row with a leftmost one. Let Jᵢ be the first protected
address whose bit complements every 2ⁱ ticks while all earlier cells
repeat. Stage n uses i = 2n and P = 2ⁱ. At a launch, D and B are
the bits at Jᵢ and Jᵢ₊₁. The target K is Jᵢ₊₂. Wait for

    s = floor((K − Jᵢ − 2) / 2)

ticks, then sample the old C at K. The four consecutive cells ending
at K now hold U,U,0,C. The next tick writes C XOR U. The launch
phase and three fixed signs z, l and r for the stage give

    U = z XOR ((D XOR l) AND (B XOR r)).

To choose the phase, start after the addresses have settled. Take
four samples of C spaced P ticks apart. Sliding that quartet forward
by P complements its XOR because the first C is replaced by its
complement. Somewhere along the way a single tick changes the XOR.
Use that phase. The corresponding four values of U then have odd
weight. D,B run through all four pairs and U repeats every four
launches. This gives exactly one exceptional pair, hence the formula.
It holds for every launch, including both old target choices and
every finite assignment of further digits after settling.

The formula applies to the calibrated phases. An isolated change to
D is a separate causal test. Its rightmost difference reaches one
of the two U cells at the sampling tick. For even separation it
changes the write. For odd separation it changes the other U cell,
disturbs the guard and leaves the first write alone.

## Following the answer

Call the stage's launches q, spaced P ticks apart. The next stage
uses spacing 4P. For q = 4u + h choose next launch u or u+1 by a
fixed table on h. Compare the answer at launch h with D at launch
zero of the next stage. If they differ, take u+1. Both values
complement each time u increases by one. Thus every answer reappears
as the next raw control at K. The delay depends only on D,B, which
determine h. At launches q and q+4 the K values remain opposite
through every intervening tick and forever. Every lower cell agrees
between those two trajectories.

The current register starts with D,B at launch. Its suffix starts
with C at the sampling tick. At any fixed h this suffix and the
next register both have digit j complementing after 2ʲ increments
of u. Converting between the two gives a unitriangular permutation
on each finite prefix. Each output digit is the corresponding input
digit XOR a function of lower input digits. Knowing the consumed
D,B recovers the entire suffix. The register beyond the settled
digits uses the eventual phases of the cells. For any finite
execution and precision all requested values can be made physical
by starting sufficiently late.

For a desired unary operation f, take B = f(0) XOR f(1) XOR r,
using the stage's sign r, and C = f(l) XOR z. This code works for
either D. A backward compiler first chooses a terminal launch with
the desired answer and additional word. Given the later launch and
earlier D,B, invert the timing rule to recover the earlier launch.
The required answer forces the right old C. A sufficiently late
launch gives a finite initial patch whenever the original seed is
finite.

There is a limit to loading by launch number alone. Once at least q
gates have passed, the launch index is zero or one. For a fixed
device at a given later stage that leaves at most two registers.
The stage calibrations can still change. The construction gives no
general feedback rule for generating a program from prior writes.

## Verification

Import [TransitSweepDemo](../../../Rule30/TransitSweepDemo.lean). Theorems
in `Rule30.Transit.Sweep` include `toffoli`, `physical`, `held`,
`handoff`, `reverse`, `run_script`, `loaded`, `isolated`, `seed.finite`,
`limit`, `Example.cells`, `Example.starts` and `Example.gates`.

    make orbit_fast
    python3 -m research transit_sweep
    python3 -m unittest discover -s tests -p 'test_transit_sweep.py'

The Python replay constructs the seed as adjacent time profiles,
checks the first 33 rows through the fifth address, and compares
both gates on 64 linked launches against the native Rule 30 runner.
Lean checks the five addresses directly from the finite seed using
packed kernel computation.
