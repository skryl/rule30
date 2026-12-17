# Two fixed input sites for every four-state update

Each step takes one bit d and the two live state bits A,B. The next
state can be **any** pair of Boolean functions of those three arguments.
Equivalently, prescribe one of the 256 maps on four states for d=0
and any one of them for d=1. The two maps can be changed at every step.

Every one of these 65,536 pairs uses the same two input sites and the
same output date. Two sites are optimal for this type of conditional
shift. The program runs in nine [Lamp](../east_lamp/README.md) slots per
step. The [eleven-slot compiler](../east_lamp_short/README.md) uses fewer
types of instructions and needs up to three sites.

## Input and observation

Choose an initial pair q₀, a sequence of map pairs F and a binary
stream d. Define q_{j+1} = F_j(d_j,q_j). Compile a single initial row.
It evolves by ordinary Rule 30 with no edits. The initial sites +209
and +219 hold q₀. Everything from +698 to the east can be arbitrary.
For every j starting at zero, both of these raw initial cells equal d_j.

    −35626 − 112860j
    −73246 − 112860j

These are the only two instructions whose logical arguments depend on
d_j. The rest of the physical western encoding can also depend on the
input through calibration of earlier commands. Replacing just these two
cells on a previously compiled row is outside the guarantee.

Use x(t) = −12 − floor(6t/13). At every tick pack the 45 bits from
x−38 through x+6 into an integer, westernmost bit least significant.
Check for 23943106602816. The pair at x+76 and x+81 is then q_{j+1}.
For any fixed set S of states, a match with the observed state in S
occurs exactly when

    t = 75887 + 77220j    and    q_{j+1} ∈ S.

No input, history, program lookup or external clock phase enters the
local test. For periodic sampling one may omit the marker and read both
bits at the dates above. Alternatively, the two write ports can be
sampled at x+517 on ticks 70512 + 77220j and 79092 + 77220j.

[The trajectory proof](../../../Rule30/DrumEastLampDouble.lean) proves
`dependence`, `inputs`, `clock`, `pair`, `accepts`, `physical` and
`reuse`. Only the current two generated bits feed the next step. As a
separate diagnostic, replace the second generated bit at its port by v.
[Feedback](../../../Rule30/DrumEastLampDoubleFeedback.lean) proves in `future`
that all subsequent pairs follow the same remaining program and inputs
from that altered state.

## The instruction set

Each instruction keeps B and writes a new bit. In six ordinary slots
any of the sixteen binary truth tables is allowed. The two input
instructions occur at offsets 2 and 5, counting from zero. They use
one of these six pairs of truth tables, possibly in reverse order.

| Low input | High input |
|---|---|
| A | A XOR B |
| A | A AND B |
| A XOR B | NOT (A XOR B) |
| A | NOT B |
| A | NOT (A OR B) |
| NOT (A OR B) | NOT (A AND B) |

The first two families come from the [original transducer](../east_lamp_transducer/README.md).
The [extra route checks](../../../Rule30/DrumEastLampExtraCheck.lean)
verify the other four with both pin polarities, both pin values and
every old pair. Normal XOR emits the output marker, so a quiet slot
requesting XOR instead uses the first conditional family with a
constant high control. Only the final ninth slot emits the marker.

The search builds maps simultaneously for the two input branches.
Two prefixes reaching the same ordered pair of maps are interchangeable
for the rest of the search. Keeping one per pair suffices to cover
all targets after eight slots. For a desired pair of new bits U,V the
search targets (U XOR V,U) just before the last XOR. The
[table](../../../Rule30/DrumEastLampDoubleTable.lean) stores four instruction
bits per slot per target. The [kernel checker](../../../Rule30/DrumEastLampDoubleCheck.lean)
evaluates all 65,536 lanes in parallel for each of the eight choices of
A,B,d.

## Why one read cannot suffice

Suppose the low branch must preserve every state and the high branch
must cycle 00 → 01 → 10 → 00, leaving 11 fixed. Both are permutations.
Allow arbitrary four-state operations before and after one conditional
instruction. If changing its input can only change the second output
coordinate, then the two possible answers for any old state must be
in the same column of a common two-by-two decoding table.

The three old states on the cycle require the pairs {00,01}, {01,10}
and {10,00}. Every two of these pairs contain three states between
them, so each needs its own column. The decoder has only two columns.
[Bound](../../../Rule30/DrumEastLampDoubleBound.lean) formalizes this argument
in `factor` and `necessary`. Its `sharp` theorem shows that both read
positions are essential for this example. The bound is specific to
the stated four-state interface. It sets no lower bound on other
geometries or on the time to perform an update.

## Finite inputs and replay

[Finite](../../../Rule30/DrumEastLampDoubleFinite.lean) proves that a quiet
eventually periodic west and blank east give exactly n output dates
and no other hits for all time. With blanks instead on both sides
of [−10641 − 112860n, 697], the all-tick guarantee extends through
7247 + 77220n. Both versions keep the two literal sites per input.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_double 1 --a 0 --b 1
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
PYTHONPATH=. python scripts/drum_east_lamp_extra.py | cmp - Rule30/DrumEastLampExtraTable.lean
PYTHONPATH=. python scripts/drum_east_lamp_fixed.py | cmp - Rule30/DrumEastLampDoubleTable.lean
lake build Rule30.DrumEastLampDoubleFeedback
```

The example checks all 84,468 ticks for one step. Only the pair 11
is reported, at tick 75887. A separate [test](../../../tests/python/drum/test_drum_east_lamp_double.py)
applies a second update. Changing site −35999 at tick 79092 changes
the next reported pair from 10 to 01.

The compiler theorems are in `Rule30.DrumEast.Lamp.Branch.Double`
and additional physical route checks in `Rule30.DrumEast.Lamp.Branch.Extra`.
[Mealy output](../east_lamp_mealy/README.md) adds a second detector to
see the current input alongside the old state.
