# One Rule 30 tick per control decision

Choose any nonempty finite cycle of two-counter instructions. A
successful instruction may continue to the next phase or halt.
DECJZ also has an independent zero exit, with the same two choices.
Either register may be incremented or tested at any phase.
The initial registers X and Y are independent natural numbers.

A single finite patch on a period-143 left exterior and blank right
exterior implements the program. A low physical state reports that
the source has already stopped. The bit written at each tick is a
literal input to the next gate. The **same fixed detector 0011 at
sites −2 through 1** eventually fires exactly on the halting inputs.
No terminal instruction number, winning register or computed halt
time appears in the input.

## The physical connection

For a line of L gates put J = 13 + 105L. At tick t the incoming
state B is at j = J−t and the two controls a,b are at j−2,j−1.
Rule 30 writes the next state at j−1 one tick later.

```text
next = a XOR (b OR B)
```

To implement any Boolean transition F choose a = NOT F(1) and
b = F(0) XOR a. This gives all four maps including inversion and
both constants. After a gate, every site strictly below its output
is independent of B and every site above B. The lower inverse
takes the requested stream of control pairs and a fixed terminal
pad. It never asks for a selected PC, an initial control bit or a
branch result. In particular, changing the initial control bit
changes just one cell of the launch. The same construction works
for an empty command stream.

The entire finite patch has **8 + 105L cells** starting at site 6.
After L ticks the final bit feeds the period-143 socket directly.
A low gives a first detector hit at 209L + 26. A high gives permanent
silence. At any intermediate tick one may edit the current wire and
leave every other site intact. The remaining commands then act on
the edited bit at the original sites and times, through the same
receiver. [Line.intervene](../../../Rule30/CompassGrowthCounterLineStream.lean)
covers every cut of the stream.

## Programmable early stopping

For this family the input bit is high. The controls are two copies
of the current instruction's potential exit signal H. Consequently
the gate writes B AND NOT H. Its output can stop the run only while
the input is still live. A previously low state stays low. For a
live DECJZ, H is a constant, a threshold bit, or its complement,
according to the two program flags.

The operation schedule ignores the exit flags. For each register
it maintains two input-independent offsets. After a potential
prefix the amount from initial value a is

```text
max(0, a − debit) + credit
```

An INC increases credit. A DECJZ uses one credit if possible or
increases debit otherwise. Thus a zero comparison is a single input
threshold a ≤ debit when credit is zero. Positive credit disables
that comparison. Both the stream and the lower patch are constructed
even past any possible early exit.

Write M for the number of phases. One complete cycle acts by the
same saturating offset formula. If credit exceeds debit the register
grows by at least one per pass. Otherwise the value either decreases
or reaches a fixed point, which can also be a positive floor. Once
X+Y+M cycles are complete, every test repeats with period M.
One further complete cycle suffices for detection. Hence

```text
L = M (X + Y + M + 1)
```

works for every table, including increment-heavy programs. This
bound uses neither the input split nor any instruction bit. If the
source continues forever, every remaining ordinary tick after the
line still realizes a nonhalting source step in the simulation
relation. Only the prepared interval claims a physical instruction
wire at every step.

## Replay

```sh
lake build Rule30.CompassGrowthCounterLineInput
python3 -m research compass_growth_counter_line 2 1 --backend python
python3 -m research compass_growth_counter_line 1 2 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_line.py'
```

The example cycles through DECX, INCY, DECY and DECY. Only the
first and last tests may halt, both on zero. On (2,1) the final
Y comparison stops the machine after eight instructions. On (1,2)
the first X comparison of the second pass stops it after five.
Both use 32 gates and have their first 0011 at tick 6714.
Python checks every physical control triple, every source step and
every detector tick through the deadline. Permanent silence in the
absence of a hit follows from Lean.

The binary format uses three framed strings followed by the
little-endian bits of Y. The framed fields are M−1, the concatenated
four-bit instructions, and X. Each data bit is preceded by 1 and the
field ends in 0. Instruction bits are Y-axis, DECJZ, normal halt and
zero halt. The last bit is ignored on INC. All integers have a
nonempty little-endian representation.

## What this establishes

The control wire and stationary alarm are physical. Register offsets
are calculated while preparing the input. This family has a single
continuing successor per phase and a decidable halting problem. The
line alone gives no unbounded feedback of newly computed arithmetic
into an arbitrary program.

The namespace is `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line`.

| Results | Scope |
|---|---|
| [driven, Ready.written and Ready.next](../../../Rule30/CompassGrowthCounterLine.lean) | Arbitrary unary transfer and lower-stream independence |
| [Ready.first, quiet and intervene](../../../Rule30/CompassGrowthCounterLineWall.lean) | All-time fixed receiver and independent wire edits |
| [encoded and isolated](../../../Rule30/CompassGrowthCounterLineCode.lean), [gate and continuation](../../../Rule30/CompassGrowthCounterLineStream.lean) | Linear-size launch and physical sites |
| [Offset.stable](../../../Rule30/CompassGrowthCounterLineOffset.lean), [periodic and repeats](../../../Rule30/CompassGrowthCounterLineCycle.lean) | Eventual repetition of all potential zero tests |
| [Latch.complete](../../../Rule30/CompassGrowthCounterLineLatch.lean), [Latch.observed and alternative](../../../Rule30/CompassGrowthCounterLinePhysical.lean) | Horizon and exact connection to the source |
| [Latch.simulation](../../../Rule30/CompassGrowthCounterLineSim.lean), [Latch.correct](../../../Rule30/CompassGrowthCounterLineInput.lean) | Two.Realizes and universal input format for this family |
