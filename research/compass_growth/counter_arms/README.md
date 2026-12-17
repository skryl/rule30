# A physical bit selects the arithmetic instructions

A two-counter machine has two equal-length instruction words. At
each round the incoming Rule 30 bit chooses **which word runs**.
The two words can operate on different registers, use different
opcodes and give different intermediate amounts. Their full-round
maps agree. Each word's final instruction writes the selector for
the next round, and a low-arm test can halt earlier.

A single one-site change at a round boundary selects the other
instruction sequence with the same two source amounts. The same
fixed 0011 receiver at sites −2 through 1 reports the correct
unbounded halting answer in either case. Its first possible firing
time is independent of both the chosen arm and the program text.

## The two-word program

Let M ≥ 1 be the common word length. The ordinary `Two.Instr` table
has labels (phase, arm) and HALT. Each phase executes one INC or
DECJZ on either register. The low arm starts with DECX and contains
no INCX. The high arm may use all four operations. A zero DECX on
the low arm halts immediately. Otherwise each arm proceeds to its
next phase until its final operation, whose normal and zero edges
can independently select either arm of the next round.

A word's effect on each register has the form

```text
max(0, initial − debit) + credit
```

INC raises credit. DEC consumes an available credit, or increases
debit when credit is zero. **Both words must have the same final
pair of offsets for each register.** This can be checked directly
on the two instruction lists. It implies that every round starts
with the same amounts whichever arm ran earlier. At an interior
phase, the two candidate amounts depend on the incoming selector.

For example, DECX INCY DECY and INCX DECX DECX have the same
full-word map. They disagree on every intermediate configuration
with X positive. There is no common bound on how far amounts may
diverge over this class. For any d ≥ 1, take d copies of DECX and
then d of DECY, in the opposite order on high. Start with X = x+d,
Y = y+d. At tick d the low source has (x,y+d) and the high source
has (x+d,y). In both launches the arm bit at that tick is the
actual Rule 30 site, with exactly one initial site changed.

## What the row carries

The [control line](../counter_line/README.md) implements both
candidate successor bits at each visit. No selector occurs in its
prepared lower half. On interior phases each live arm retains its
bit. At the final phase the two images are computed from the two
potential tests. The low output is forced low when the total number
of scheduled low DECX operations through that tick exceeds the
initial X. This is one additional threshold. It retains every
previously halted path. For a live low input it triggers precisely
on a zero DECX. Thus no path through the arm choices is computed
while constructing the pins.

Let N = M(X + Y + M) and D = N + M + 1. The patch starts at 6,
has 8 + 105D cells, a fixed period-143 left exterior and a blank
right exterior. The live selector at tick t is at 13 + 105D − t.
The written site one position to its left is the next selector.
This reads out the source arm at every active tick through D.

By N any surviving arm starts with X empty. The two hypothetical
test schedules have become periodic. If the wire remains high
through a full stable round it stays high on the source indefinitely.
If it falls, the following guard confirms a halt. The stationary
detector fires for the first time at 209D + 26 on halting inputs
and stays silent forever on nonhalting ones. The simulation includes
all ordinary ticks. Physical arm readout ends at D.

At a round boundary t ≤ N, one can overwrite the selector alone.
While the source is live this keeps both registers unchanged and
changes only its PC. The complete verdict still holds, and the
absolute first-hit time remains 209D + 26. After a prior HALT the
same formal restart uses the hypothetical scheduled amounts. There
is no such same-register restart claim for an interior phase.

## Opposite orders and the exact effect of an edit

In the two-tick example the low path performs DECX then DECY.
The high path performs DECY then DECX. Each final test selects
high at zero and low otherwise. While both amounts are positive
either choice returns to low with the same new amounts. With Y
empty and X positive, the orders alternate. A high path with X
empty stays high forever.

* For X = 0 the receiver fires exactly on initial low.
* For X positive and Y = 0 it fires exactly when the initial bit
  equals X modulo 2.
* With both positive it fires exactly when max(X − Y, 0) is even.

Flip the moving site at tick 2n, with 2n ≤ N. The final answer
**changes exactly when n ≥ min(X,Y)**. The first register to empty
sets the boundary. Neither its identity nor that time is supplied
to the program.

On (5,2) with initial low, the natural wire at tick 4 is low and
the source loops. A flip there changes DECX into DECY. The two
branches have (2,0) and (3,0) at tick 5, then both have (2,0)
at tick 6 with opposite labels. The edited row first produces
0011 at tick 4415.

## Reproduction

```sh
lake build Rule30.CompassGrowthCounterArmsSpan
python3 -m research compass_growth_counter_arms 5 2 --backend python
python3 -m research compass_growth_counter_arms 5 2 --flip 4 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_arms.py'
```

Python builds the launch, checks the physical triples and socket,
compares the source PC and amounts against both profiles, and
samples every detector tick through the deadline. The tests cover
all 27 balanced pairs of three-operation words and all 16 settings
of their four final edge bits. Permanent silence follows from Lean.

The binary input consists of the initial arm bit followed by the
[control-line format](../counter_line/README.md) for M−1,
table, X and Y. The table contains the framed low word followed by
the unframed high word. Each cell uses four bits giving the Y axis,
DECJZ, normal arm and zero arm. The last two bits matter only at
the final phase. Python checks admissibility. The Lean correctness
theorem takes admissibility as a hypothesis.

## Scope

The selected word is physical. Its register values are recovered
from the initial amounts, the phase and the selected arm using
symbolic offsets. The two paths must rejoin at round boundaries
in register space, and this yields a decidable halting bound.
Arbitrary counter-dependent arithmetic feedback remains open.

The namespace is `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms`.

| Results | What they prove |
|---|---|
| [Valid.same and progress](../../../Rule30/CompassGrowthCounterArms.lean), [permits](../../../Rule30/CompassGrowthCounterArmsGuard.lean), [Start.agrees](../../../Rule30/CompassGrowthCounterArmsPath.lean) | Register agreement at boundaries and actual instruction steps |
| [Start.stays](../../../Rule30/CompassGrowthCounterArmsPeriod.lean), [Start.complete](../../../Rule30/CompassGrowthCounterArmsDeadline.lean) | Uniform horizon for any admitted suffix |
| [Loaded.live and written](../../../Rule30/CompassGrowthCounterArmsWire.lean), [Loaded.alarm and switch](../../../Rule30/CompassGrowthCounterArmsAlarm.lean) | Physical selection and one-site alternate execution |
| [simulation](../../../Rule30/CompassGrowthCounterArmsSim.lean), [single and correct](../../../Rule30/CompassGrowthCounterArmsInput.lean) | Fixed detector and binary presentation |
| [Race.alarm](../../../Rule30/CompassGrowthCounterArmsRace.lean), [Race.washed and reversed](../../../Rule30/CompassGrowthCounterArmsEffect.lean) | Comparison, parity and the exact change in sensitivity |
| [Span.valid and midpoint](../../../Rule30/CompassGrowthCounterArmsSpan.lean) | Unbounded intermediate differences after changing one site |
