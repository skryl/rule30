# Eleven slots for any input-selected four-state transition

The [Lamp transducer](../east_lamp_transducer/README.md) compiles the
two branches of a transition into three conditional Boolean gates.
Compiling the entire transition at once cuts the elapsed time in
half. It uses **at most three copies of each incoming bit**. This
number is optimal in the instruction set used here, even if extra
time is available. [Double](../east_lamp_double/README.md) adds four
instruction families to lower this bound to two fixed sites per step.

The two generated state bits are the operands of the next transition.
An external stream supplies the third operand. For every sequence of
tables F and every binary input sequence d, start in any state q₀ and
let q_{j+1} = F_j(d_j,q_j). One initial row evolves by unedited Rule 30.
The western program is independent of q₀. The initial sites +209 and
+219 store q₀ and the eastern background from +698 can be arbitrary.

## One test at all ticks

Use x(t) = −12 − floor(6t/13). Read the 45 sites from x−38 through x+6
as an integer with the westernmost bit least significant. Test for
23943106602816. At the same tick read the pair at x+76 and x+81.
For any fixed set S of states, a match with a pair in S occurs
**exactly** at

    t = 93047 + 94380j    for j ≥ 0 with q_{j+1} in S.

Neither the test nor the path uses the program, the input, or earlier
observations. The marker itself occurs exactly once per group, even
when the program or input keeps changing. The dates also give a
periodic sampling rule with no marker test needed.

| Event for group j | Tick | Offset from x(t) |
|---|---:|---:|
| First write port | 87672 + 94380j | +517 |
| Marker and raw pair | 93047 + 94380j | +76 and +81 |
| Second write port | 96252 + 94380j | +517 |

[Short](../../../Rule30/DrumEastLampShort.lean) proves `pair`, `clock`,
`accepts`, `reuse` and `physical`. In `reuse`, the two actual observed
sites feed the next transition. A separate
[feedback experiment](../../../Rule30/DrumEastLampShortFeedback.lean)
changes one cell at the second write port. The theorem `future`
proves that all later observed states follow the same remaining
tables and inputs with the replacement bit in the state.

## Joint search and its certificate

Represent a state by i = 2A + B. A byte gives the next state for
each i in bits 2i and 2i+1. A pair of bytes specifies both input
branches, so there are 65,536 transition tables. The search starts
at two copies of the identity map e4. Each instruction prepends B to
the bit written at the new second position.

| Instruction | New second bit |
|---|---|
| Ordinary gate | g(A,B) for a fixed binary truth table g |
| Conditional front | A XOR (B AND v) |
| Conditional restriction | A AND (B OR NOT v) |

Here v is the incoming bit or its complement. Ordinary XOR is reserved
for the marker and always finishes the group. Thus the first ten
slots must prepare (U XOR V,U) for a target pair (U,V). At each
depth the search keeps only a cheapest word per map pair. For any
fixed suffix, two words reaching the same pair have identical effects,
so the cheaper prefix suffices. The number of tables found per cost
at depth ten is

| Literal input sites | Tables |
|---:|---:|
| 0 | 256 |
| 1 | 6,240 |
| 2 | 31,200 |
| 3 | 27,840 |

For a conditional instruction i within group j, the raw initial site
−10546 − 12540(11j+i) equals d_j. Which slots are conditional depends
only on the prescribed table. The physical calibration compensates
for earlier western commands. The compiler uses no future generated
state when installing an input.

The [certificate](../../../Rule30/DrumEastLampShortTable.lean) uses 65,536
lanes. Each lane is indexed by two eight-bit ternary truth tables
for U and V. The [checker](../../../Rule30/DrumEastLampShortCheck.lean)
executes all lanes in parallel for each triple A,B,d. It verifies the
two resulting truth tables, excludes illegal or early marker opcodes,
and checks that no lane reaches a fourth conditional instruction.
The Lean proof uses kernel reduction. It does not depend on the search
finding the shortest word or on the counts in the table above.

## Why three sites are sometimes necessary

Consider a transition that leaves every state unchanged for d=0 and
resets every state to 00 for d=1. The d=0 branch must preserve all
four states at every step. A single merger would persist through
all remaining instructions. Therefore every ordinary gate in such
a program is a permutation and cannot merge any states for d=1
either. A conditional front is always a permutation. A conditional
restriction can merge at most one pair, so the reset requires at least
three conditional instructions. [Bound](../../../Rule30/DrumEastLampShortBound.lean)
formalizes this argument in `necessary`, `lower` and `sharp`.
This bound concerns the stated instruction set and the number of input
occurrences. It does not impose a minimum duration on other constructions.

## Finite words and replay

[Finite](../../../Rule30/DrumEastLampShortFinite.lean) proves an exact all-tick
result on an eventually periodic west and blank east. The program
turns quiet after n transitions. With zeros instead on both sides
of [−10641 − 137940n, 697], the result holds through tick
7247 + 94380n. The program can be arbitrarily long but only the
current two state bits are carried forward as active data.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_short 1 --a 0 --b 1
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
PYTHONPATH=. python scripts/drum_east_lamp_layers.py | cmp - Rule30/DrumEastLampShortTable.lean
lake build Rule30.DrumEastLampShortFeedback
```

The default table resets on zero and increments on one with A as
the low bit. The example checks 101,628 ticks, observing only state
11 at tick 93047. [Tests](../../../tests/python/drum/test_drum_east_lamp_short.py) also
compare two physical runs with a second transition using map 9c on
both branches. The unedited sequence is 11, 10. Changing only the
port at tick 96252 on site −43919 gives 11, 01.

All new theorem names here belong to
`Rule30.DrumEast.Lamp.Branch.Short`.
