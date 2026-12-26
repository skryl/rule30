# Computational complexity in Rule 30

**[NC¹-hardness of ordinary Rule 30 prediction](UNIFORM.md)** is the
strongest general lower bound established here for a single explicit
start and one raw output. The Lean proof covers logarithmic-depth
circuits with shared gates and [a uniform compiler](UNIFORM.md)
from alternating logarithmic time. A cell address determines just
one path through the source computation.

[Two repetition trees](SUCCINCT_GATE.md) suffice for PSPACE-complete
prediction on a specified timed layout and on a separate
[fixed first-report layout](SUCCINCT_FIRST.md). Each tree uses only literal
bits, concatenation and binary repeats. The high cells of the two
words are disjoint. Even looking up an initial bit in a single tree
is P-complete. This latter result concerns decoding alone.
[Printing both tracks with one tree](SUCCINCT_SINGLE.md) can cost
exponentially more bits, including on the timed formula compiler.
The prescribed timed scan on one merged tree is in logspace.

[Compact starting words](SUCCINCT.md) allow nested repetitions on a
fixed western controller. The first r selector visits need at most
21r eastern cells, regardless of the full input width. This is a
different input format from the address tables below.

[Binary addressing by a physical counter](CHARGE.md) retrieves a bit
from an independent compact table and feeds the next gate. A second
installation computes the sum and NOR of corresponding entries in
two tables. Three stationary receivers report each sum without a
supplied clock. A separate two-site input adds a carry at one
selected record. The expanded counter has exponential length.

[A population test selects an instruction](CLOCK_SELECT.md) on an
explicit row. After repeated register reads, a zero word selects
E XOR A while any high bit selects E XOR (A AND B). The final
clock and site depend only on the length. This proves one such
selection on the running panel. A [five-register version](LIVE_SELECT.md)
chooses between two live operands. The result affects another
register on the next tick.

[A two-register program](DOT_PROGRAM.md) receives the nonzero bit
of a population count plus a dot product. Each instruction applies
any binary Boolean function to two physical registers. The eight
affine tables preserve the second input and the others clear it.
The finite program is installed before launch.

[A sequence of full additions](TRIO.md) uses three independent
compact inputs. Every 32,915 ticks adjacent sites contain the two
sum digits. The next step tests for zero and one. Each record starts
in the same phase, and the inputs advance in a predetermined order.

[A three-word adder with carry](TERNARY.md) propagates a trit
between records. A second layout counts carries of two and uses
the count to control later gates. For one encoding a single cell
reports the first triple intersection, with no further hits even
on the infinite blank suffix. Its observation site moves.

[Two adjacent input cells](PACKET.md) on a single period-67 background
give NAND at a fixed five-cell detector. A list of such pairs reports
the first one containing a zero. Binary repeats can put this event
exponentially far away using a short description.
A [four-input version](CUBE.md) also uses a generated product to flip
a target bit on the same wave. A [signed counter](CUBE_COUNTER.md)
uses a moving clock break to control a second break and a stationary
alarm. Its shared guard grows linearly in the chosen delay.

[A fixed first report](RACE.md) at sixteen adjacent sites classifies
an entire initial-row template without an input clock. The question
is P-complete with high-first address tables and PSPACE-complete with
low-first tables. Later appearances are unconstrained.

[Rigid eight-tick waves](RIGID.md) have only 205 possible phases.
On a command phase, keeping 14 eastern sites protects the moving
contact indefinitely. Keeping 17 protects the entire gate window.
Both bounds are sharp for these whole-row backgrounds.

What can one predict from one row, and what does the input encoder
have to do first? The answer changes when a physical row is replaced
by a program, a symbolic pattern, or a family of possible initial rows.

**Turing universality is open here.** The target remains a fixed
local signal on one orbit from a finite change to fixed periodic
backgrounds, equivalent to halting of a universal source. Finite
complexity results test the mechanisms needed for such a proof.

One [119-site layout](WEST.md) realizes every four-input Boolean
function on blank backgrounds. The chosen location and tick give a raw
result which repeats in a westbound frame. This is a finite family of
external reads. The unbounded hierarchy on the same front still requires
a way to compose more operations efficiently.

The [moving clock](STRIDE.md) supplies 32 autonomous phases and
uses a physical pulse train to complement a stored bit. A separate
[finite transmission bound](WINDOW.md) limits how long count-preserving
zero tests can be prepared by returning the same Q clock. The
[original whole-pulse layout](WINDOW.md#the-original-whole-pulse-layout)
lasts for at most 94 vertex slots at every positive width. Even with
unrestricted preparation a count-preserving [scan trigger](WINDOW.md#linear-trigger-time-with-unrestricted-preparation)
requires linear time in the number of states.
A fixed Q sensor with a continuation-independent prefix and exact
continuation return can [keep unbounded outputs](WINDOW.md#bounded-output-or-translation)
only by adding a constant and emitting a count-independent bit.

## Problems and evidence

| Problem | Established | Remaining |
| --- | --- | --- |
| Predict one cell after t ticks given 2t+1 initial bits | [NC¹-hard under DLOGTIME-uniform positive projections](UNIFORM.md). Direct simulation is in P. | Next targets include simulating logspace branching programs and P-hardness under logspace reductions. |
| Scan a branching program (L) | [Physical scans](SWEEP.md) at widths 3, 6, [10](DRIFT.md) and [30](THIRTY.md) keep the zero decision on the orbit. The compiler admits deterministic changes in the count. | [Independent inputs at widths 10 and 30](SHIELD.md) cost exponential time. Achieve polynomial cost at growing widths with this wiring. |
| Follow a partial function (L) | [Three calls per midpoint and one shared test](SHARED.md) with direct positive inputs. Cycles and dead ends are allowed. | Reduce quasipolynomial explicit size to polynomial. |
| Multiply permutations (L) | [Two calls per label plus one](PERMUTE.md) at every doubling, with direct positive matrix inputs and a separate stationary alarm. | The explicit initialization is quasipolynomial. |
| Directed reachability (NL) | [One row from unsigned edge bits](REACH.md) covers all directed walks. A [nonuniform compiler](MIX.md) with shared parity tests reduces the leading term in log₂ time from 2d² to d² on 2^d vertices. | Reduce the quasipolynomial physical cost to polynomial for explicit prediction. |
| Count layered paths modulo two (⊕L) | [One positive edge projection](PARITY.md) computes an entry of a product of Boolean matrices over GF(2). The problem given the matrices is ⊕L-complete, or L-complete on deterministic layers. | Each doubling of path length costs a factor of 6N in width N. Make the explicit row polynomial. |
| Route optional switches (L) | [Any fixed topology](SWITCHES.md) with positive enable pins. The proved bound depends only on the number of switches. | The cost remains quasipolynomial. A [polynomial alternative](SWITCH.md) needs a physical conditional exchange at zero. |
| Evaluate a CNF or DNF | [Linear physical time and space](../../bobbin/relay/TWENTY_THREE_LOGIC.md). One unsigned pin per literal occurrence, unbounded fan-in at both layers, a single raw bit at site zero. | The [depth-three compiler](../../bobbin/relay/TWENTY_THREE_LOGIC_DEEP.md) also has linear cost. Can we retain this at every fixed depth? |
| Compare a count to a threshold | [One literal cell per vote](../grid_revisit/MAJORITY.md). A fixed two-sample event signals at least k votes. This includes strict majority and an all-time rejection guarantee. | Compose threshold gates at polynomial cost. A single threshold does not implement all of TC⁰. |
| Quantify symbolic starts | [SAT, counting and quantified prediction](#questions-about-many-starts) preserve answers under a linear-symbol compilation. | Each assignment starts its own orbit. The quantifiers are part of the question. |
| Predict one physical run from address tables | [P-complete reading high digits first, PSPACE-complete reading low digits first](ADDRESSED.md) on four specified fields. [Binary decision diagrams](BINARY.md) suffice even when printing every raw cell of the timed template or the [first-report template](RACE.md). | The expanded physical row and clock can be exponential in the description. |
| Read a single initial cell in a repetition tree | [P-complete under logspace reductions](SUCCINCT_GATE.md#why-one-bit-of-a-tree-is-p-complete). | No evolution is needed for this lower bound. |
| Predict from the OR of two repetition trees | [PSPACE-complete on a checked timed layout](SUCCINCT_GATE.md) and for a [checked first report](SUCCINCT_FIRST.md), PSPACE-hard and in EXPTIME for arbitrary words, binary time and site. | The polynomial-space scan uses the layout. Its upper bound need not extend to other rows. |
| Predict explicit five-rule Bobbin | [P-complete for queue emptiness after a unary number of commands](../../bobbin/logic_return/Processor.md). Eventual exhaustion is P-hard. | Transfer these circuits to a raw Rule 30 answer at polynomial cost. |
| Predict compressed five-rule Bobbin | [A PSPACE-complete source problem](../../bobbin/logic_return/Complexity.md) with a grammar for the starting queue and a unary sweep count. | The expanded queue may be exponentially long. Transferring a compressed source is a separate task. |
| Execute a width-five branching program | [Every pair of five-state maps](MERGE.md) works with unsigned input sites, including irreversible merges and resets. One bit selects the map per instruction. | Can the state set scale while keeping this wiring? |
| Query arbitrary finite functions | [A literal selector](../lookup/SELECTOR.md) accepts every arity with copies of address bits. The [binary encoder](../lookup/ADDRESS.md) needs each address bit once and emits the corresponding pulse count. | A full truth table has exponential size in the address width. A compact circuit simulation needs another strategy. |
| Space-bounded iteration | Predicting a bit of a finite ring at a binary-encoded time is in PSPACE. Store the current ring, the next ring and a binary clock. | A compact configuration that repeatedly executes its own instructions. PSPACE-hardness is open here. |
| Unbounded halting | [A bounded test](../../two/barrington/README.md) accepts a chosen horizon. The [fixed universal source](../../track/spool/forecast.md) has a stop bit. | The same Rule 30 orbit must maintain the working memory, choose further instructions and trigger its own alarm without any advance horizon. |

These questions have different resources. They do not form a list of
known strict containments. In particular the input here is the entire
local dependency cone, **not** a single integer specifying time on
the one-live-cell orbit. An existential or quantified question about
many initial rows must be stated separately from ordinary prediction.

## A fixed-cell prediction lower bound

Let PRED(t) send a word of length 2t+1 to the central bit after t
Rule 30 updates. Bits beyond the word cannot influence that answer.
For every n ≥ 0, the same value t = 432n + 430 works for two
reductions. Only the assignments to a set of fixed input positions
change. A projection supplies either a constant or one input bit at
each position, with no combinations computed in advance.

| Property | Parity | Nonzero modulo 3 |
| --- | --- | --- |
| Command block for x | x00 | xx0 |
| Raw sites for bit j | −33 − 636j | −33 − 636j and −245 − 636j |
| Raw output | Number of ones is odd | Number of ones is not divisible by 3 |

Start with a fixed template in sites −636n − 651 through 0. Both
exteriors are blank. At tick t, read site −204n − 221. To use the
central-cell convention, take the 2t+1 bits around that site. This
requires only adding fixed zeros. The precomputed part of the
[executable template](residues.py) has a 32-cell header followed by
a repeated 212-cell word, clipped to length. All variable sites
contain the original bits, including the repeated bits for modulus 3.

The [three-state stream](../../bobbin/relay/TWENTY_THREE_PAIR_TRIO.md)
starts at 0. A zero command takes 0, 1, 2 to 2, 0, 1 respectively.
A one command swaps 0 and 1. Three zeros do nothing. In execution
order, 100 swaps 0 and 2, while 110 applies a three-cycle. The first
stream therefore visits 0 and 2 according to parity. The second
returns to 0 exactly at multiples of three. Append 000 to cover the
empty word. A single ordinary cell indicates that the state is
nonzero. All measurements are after initialization, with no edits.

* [Residue accumulation](../../../Rule30/ComplexityResidues.lean)
  proves the state invariant and fixed raw result.
* [Finite projections](../../../Rule30/ComplexityProjection.lean)
  proves the exact pin coordinates, that all other cells are fixed,
  and correctness after clipping. The upper and lower exteriors are
  identical for both tasks.
* [Tests](../../../tests/python/general/test_complexity_residues.py)
  compare the physical template to the independent command installer,
  change each input in isolation and replay complete finite orbits.

For any fixed prime p, suppose PRED had polynomial-size,
constant-depth circuits with unbounded fan-in AND, OR, NOT and MOD p.
Wire the above projection into such circuits. For odd p this gives
parity, and for p = 2 it gives nonzero modulo three. In either case
the resulting families have polynomial size and constant depth in n.
The [Razborov–Smolensky lower bound](https://doi.org/10.1145/28395.28404)
for distinct primes rules this out. Complementing a final gate does
not affect that argument. This is a deduction using the cited theorem.
Lean checks the Rule 30 part. This separation does not address ACC⁰
with arbitrary composite moduli or general threshold circuits.

The quadratic-time upper bound is immediate by evaluating t shrinking
rows, storing just two at once. A unary time bound also permits this
algorithm. With binary time the cone can be exponentially longer than
the clock, so the input representation must be specified.

## Questions about many starts

A symbolic instance is a string of 2t+1 symbols. Each is zero, one,
or a variable name. Assign equal bits to equal names, evolve the
resulting row for t ticks and read its center. Fix a list of distinct
declared variables, including any unused ones when counting. This
defines a function of the assignments. Evaluating one assignment
takes polynomial time by direct simulation.

For a CNF or DNF with C clauses or terms and L literal occurrences,
the compiled word has exactly 67 + 192L + 240C symbols. Each input
occurrence contributes one variable site. The symbol at a negative
literal is the **ordinary variable**, with the negation built into
the surrounding constants. The compiler scans constant-size tiles,
performs eight local steps on the all-zero template, then labels the
input positions. It needs no satisfying assignment. The size bound
counts symbols. Encoding a variable index uses logarithmically many
bits in the number of declared names.

[The window theorem](../../../Rule30/ComplexitySymbolic.lean)
preserves the result on every assignment. [The game theorem](../../../Rule30/ComplexityGames.lean)
therefore preserves satisfying assignments, their number, and any
order of Boolean quantifiers. The following classifications use the
standard complete problems for Boolean formulas in addition to the
Lean proofs of the Rule 30 reductions.

| Question on a symbolic word | Complexity | Reason |
| --- | --- | --- |
| Does some assignment give one? | NP-complete | Guess the bits and simulate. Reduce CNF satisfiability. |
| Do all assignments give one? | coNP-complete | A rejecting assignment witnesses a no. Reduce DNF tautology. |
| How many assignments give one? | #P-complete | One nondeterministic branch per assignment. The CNF reduction is parsimonious. |
| Does a prefix of alternating existential and universal choices win? | PSPACE-complete | Keep the chosen prefix and evaluate the leaves by depth-first recursion. Reduce prenex quantified CNF with the same prefix. |

For any fixed positive number of nonempty alternating blocks these
games give the matching levels of the polynomial hierarchy. Start with
existential moves for Σᵖ and universal moves for Πᵖ. Use a CNF matrix
if the final block is existential and DNF otherwise. Internal circuit
values can be introduced in a final existential block by requiring the
gate equations and the desired output. For a universal last block use
the dual statement that every incorrect gate valuation is excused.
The matrix reductions therefore need no extra alternation.

The game rules perform the quantification. The number of possible
initial rows may be exponential in the number of variables. A single
ordinary row has not been shown to evaluate an arbitrary quantified
formula at polynomial cost.

## Why five states matter

[Barrington's theorem](https://doi.org/10.1016/0022-0000(89)90037-8)
identifies nonuniform NC¹ with polynomial-length bounded-width
branching programs, and width five suffices. Quint implements all
120 permutations. A formula of logarithmic depth has a polynomial
length program. The [formula receiver](../lamp_stop/QUINT_FORMULA.md)
can report a positive answer at a fixed location and is otherwise
silent. However a backwards packing stage combines several commands
in the starting row. A separate [independent-input construction](../../bobbin/relay/TWENTY_THREE_PAIR_FIVE.md)
has a much larger physical cost. To transfer a class lower bound to
raw prediction, the same construction must meet both the input
restriction and the cost bound. The [balanced compiler](BALANCED.md)
meets both with four alternatives of identical size and delay. The
[unsigned version](POSITIVE.md) uses one site per binary command.
The [uniform version](UNIFORM.md) selects a literal by address.

## Replay

```sh
make orbit_fast
python -m research.general.complexity.residues 10111
python -m unittest tests.python.general.test_complexity_residues
lake build Rule30.ComplexityProjection
```

For 10111 the result is low for parity and high for nonzero modulo
three. The replay uses the accelerated kernel when available. The
compiler loads the individual bits. The reference popcount is used
only to check the result after the run.
