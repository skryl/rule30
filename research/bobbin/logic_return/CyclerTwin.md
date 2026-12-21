# Two stacks and a recurring output marker in five-rule Bobbin

Choose a partial two-symbol Turing transition table, a starting state
and any finite bound K. [Turing.halts](../../../Rule30/BobbinLogicReturnCyclerTwinHalt.lean)
gives **one triple of control words** that works for every finite
initial tape. The bit under the head and the two sides of the tape
are independent of the compilation. On one ordinary binary FIFO run,
for every n from 0 through K, read bit 2 (the third bit) after
**244n + 91 complete sweeps**. It is high exactly when the table has
encountered an undefined instruction by move n.

This is a finite-horizon theorem about the five-rule **source**.
The control words can depend on K. No bound on their feasible
materialization follows here. A sweep consumes the binary queue
present at its start. Its number of bit commands varies, so the
sampling rule still uses queue boundaries. Transfer to a fixed
physical Rule 30 detector is open.

## One sweep and two populations

The source uses the cyclic appendants `10000, 00100, 01000, 0, 00110`.
A high appends the current word. Every command advances, including
on a low. At a sweep boundary the exact representation keeps the
next write phase modulo five and the high positions modulo five
in order. An initial digit can be installed with one high in a
five-bit slot. The start phase here is 4.

Use U = `303`. One stack occupies repeated copies of U and the other
occupies repeated copies of `2`. The active stack alternates sides.

```text
west active    2 | front | U^(25x+r) | mid | 2^y       | last
east active    2 | front | 2^y       | mid | U^(25x+r) | last

logical update    (25x+r, y)  →  (y, a·x+b)
```

The three controls implement the paths without an external supply of
phases. The leading `2` is one persistent output marker, irrespective
of the horizon. Its state after sweep 42 is label 1 for true and
label 2 for false. The next appendant puts a high or a low at bit
2. It returns to label 2 after every completed stack instruction.
[The marker proof](../../../Rule30/BobbinLogicReturnCyclerTwinLamp.lean)
uses the phases actually returned by the entire installed queue.

[Five.group and Five.remainder](../../../Rule30/BobbinLogicReturnCyclerFive.lean)
supply five 41-sweep division paths. A group of 25 U's produces a
single `2` and preserves its entering phases. A low remainder r from
0 through 4 vanishes, shifting the first phase offered to the next
control to 4 + 2r modulo five. [Five.control](../../../Rule30/BobbinLogicReturnCyclerFivePort.lean)
separates these five cases. [Five.terminal](../../../Rule30/BobbinLogicReturnCyclerFiveRun.lean)
applies to a single register with arbitrary multipliers and a chosen
finite precision for the terminal action.

[The two-register construction](../../../Rule30/BobbinLogicReturnCyclerTwin.lean)
admits r from 0 through 3. During an active division the opposite
register preserves all y copies and promotes them to U. The active
quotient becomes a·x copies of `2`. The additive term b enters the
action of the adjacent control. [Twin.prepare](../../../Rule30/BobbinLogicReturnCyclerTwinStage.lean)
proves agreement for **every possible entering phase history** to
the remaining finite precision. A later literal string need not look
like the initial layout. In particular, counting adjacent units to
read a virtual addition can give a wrong answer. The output marker
is literal throughout.

## Turing steps

Store each side nearest cell first. Empty is zero and a symbol d
in front of a stack N becomes 25N + d. Digits 1 and 2 mean blank
and high, respectively. A pop from empty reads blank.

The initial active stack contains the current cell and the eastern
tape. The passive stack contains the western tape. One preliminary
48-sweep pop gets the current cell into the finite control. A move
now uses the western stack first and the eastern stack second.

| Tape motion | Western operation | Eastern operation |
| --- | --- | --- |
| Right | Push the written cell | Pop the new head |
| Left | Pop and remember the new head | Push the written cell |

A pop uses a = 1 and b = 0 in the quotient update. A push of d uses
a = 625 and b = 25r + d because 25(25x + r) + d = 625x + 25r + d.
Four transparent multiplications by five give this coefficient
in 148 additional sweeps. [Turing.twice](../../../Rule30/BobbinLogicReturnCyclerTwinTape.lean)
checks the common cost 48 + 196 = 244 in both directions.
[Turing.observe](../../../Rule30/BobbinLogicReturnCyclerTwinTuring.lean)
allows any predicate of state and current symbol. For halting,
the predicate stays true from the first undefined entry onward.

## What would remove K

[Turing.passes](../../../Rule30/BobbinLogicReturnCyclerTwinCriterion.lean)
is a decidable sufficient condition on a proposed family of controls
for a finite table. It assigns a triple to each of seven phases per
state, including the added stopped state. Each phase tests three
low digits. For a given digit, the three phase transformations must
hold and the entire residual must agree with the next layout after
one ordinary sweep. The control cuts themselves need not match.

Only four samples of the remaining populations are required,
(x,y) = (0,0), (1,0), (0,1), (1,1). [Twin.exact](../../../Rule30/BobbinLogicReturnCyclerTwinCheck.lean)
proves equivalence to the full normalization condition under the
specified paths. The key [interpolation proof](../../../Rule30/BobbinLogicReturnCyclerTwinTwist.lean)
allows a nonzero shift. Each additional copy prepends one output
word and rotates the entire suffix by its phase charge. Equality at
zero and one copies relates the differing cuts by the same rotation,
so induction extends equality to every count.

[Turing.unbounded](../../../Rule30/BobbinLogicReturnCyclerTwinCriterion.lean)
removes the horizon **if** the tests pass. A family passing for a
universal table remains to be found.

### A mandatory returning prefix

Even a table with one instruction that writes blank on blank,
moves right and returns to the same state gives a constraint.
Normalize each front word to its output highs after one sweep at
phase 4. [Front.writer](../../../Rule30/BobbinLogicReturnCyclerTwinWriter.lean)
proves that the head and eastern pop fronts must have the forms

```text
0^k 2323434 a
0^k 2323434 b
```

with the same k. [The seven labels](../../../Rule30/BobbinLogicReturnCyclerTwinAnchor.lean)
regenerate on all three digits at both durations in this normalized
representation. The nonempty tails must still transform the phases
emitted by this prefix into the required phases.
[The proof](../../../Rule30/BobbinLogicReturnCyclerTwinRoot.lean)
strips common zeros. At the next sweep the first high either forces
an additional zero on the digit-2 lane or writes all seven labels
on the digit-0 lane. The returning lane rules out a lone extra zero,
and no proper prefix can produce the required phase change.

A native meet-in-the-middle check found no tail through length 23
on either pair of necessary histories. This puts each normalized
front at **at least 31 highs** within this design. The proof of
the required histories is in Lean. The following counts are from
the exhaustive executable.

| Tail | First eight phases on both lanes | Complete matches |
| --- | ---: | ---: |
| Head on digits 0 and 2 | 228,439 | 0 |
| Eastern pop on digits 0 and 1 | 291,030 | 0 |

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnCyclerTwinWriter
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin 1 2 3 --east --show
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin 2 0 2 --scale 625 --add 51
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_search.cpp -o /tmp/twin-search
python -c 'from research.bobbin.logic_return.bobbin_logic_return_cycler_twin import constraints; print(*constraints(), sep="\n")' | /tmp/twin-search 23
```

[The replay](bobbin_logic_return_cycler_twin.py) specializes **one
digit** when constructing a steering word. It runs the five binary
appendants only. The first example reads a high on sweep 43 and
finishes in 48 sweeps and 24,961,476 commands. The second reads a
low, pushes blank over a high, and finishes in 196 sweeps and
8,212,997,421 commands. These exercise real individual operations.
The shared all-input, all-digits finite compiler is an existence
proof. These examples do not implement that larger compiler.
