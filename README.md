# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/#simulator)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Structures](https://rule30.computer/#structures)** ·
**[Universality approaches](https://rule30.computer/#proof)** ·
**[Complexity](https://rule30.computer/#proof?route=complexity)** ·
**[Book (PDF)](https://rule30.computer/rule30-computer.pdf)** ·
**[Book source (TeX)](https://rule30.computer/rule30-book-source.tar.gz)** ·
**[Research handoff · 21 December](research/project/handoff/december21.md)**

Can the same rule that draws a triangle from a single black cell run a
program? [Watch a two-bit register print `RULE 30`](https://rule30.computer/).
The initial row holds two input bits and 56 instructions. For 316 ticks,
each cell applies `left XOR (center OR right)`. The simulator reads one
output bit per instruction and groups the bits into seven characters.

## What can one row compute?

**[Any NC¹ computation](research/general/complexity/POSITIVE.md)** fits
in a polynomial-length row. This covers circuits of logarithmic depth
with bounded fan-in and shared gates. Each cell starts as a constant
or a copy of an input bit. After a fixed number of ticks, one
ordinary cell gives the answer. The [Lean proof](Rule30/ComplexityUnsigned.lean)
checks the input restriction, output and polynomial cost. This gives
a lower bound for predicting Rule 30 from arbitrary initial rows.

[How much work does the encoder do?](research/general/complexity/UNIFORM.md)
For uniform NC¹, a cell address and the input length suffice to name
its source in logarithmic time. The [address proof](Rule30/ComplexityUniformAccess.lean)
follows just one path and uses no input values. A binary command word
also gives a fixed NC¹-complete language inside ordinary prediction.

**[A fixed alarm for NC¹](Rule30/BobbinLogicTailPrimeRotorAcceptance.lean)**
works without a timer. Watch sites 0 through 14 for `010100011111001`.
A true circuit produces this pattern. On a false circuit, a checkerboard
advances up to site zero and locks it high before the late signal
can arrive. Lean proves silence at **every tick**. See the
[construction and replay](research/bobbin/logic_return/Prime.md).
A separate [first-arrival version](Rule30/BobbinLogicTailPrimeRotorBarrington.lean)
reports both answers. The computation still has finite length set at
launch. An unbounded program that can drive the alarm remains open.

A [five-state instruction](research/general/complexity/MERGE.md)
can now choose between any two transition tables, including merges
and resets. Each bit that varies in the initial row is an unchanged
copy of one input. All 9,765,625 pairs are covered by the same proof.

**[Can the number of states grow?](research/general/complexity/SWEEP.md)**
A [thirty-state machine](research/general/complexity/THIRTY.md) uses
59 distinct pulse counts. Every vertex can ask its own input question.
A physical zero test drives the next operation. The [Lean theorem](Rule30/ComplexityThirty.lean)
covers any finite number of layers. A [clock spacer](research/general/complexity/SHIELD.md)
keeps input bits independent at exponential cost. We still need a
polynomial-cost construction as the number of states grows.

[Directed reachability](research/general/complexity/REACH.md) takes
another route. For a graph of any size, each starting cell copies one
edge bit or a constant. One cell answers whether a path exists between
two vertices. The cost is quasipolynomial in the vertex count, so
NL-hardness for explicit rows remains open. Two refinements reduce
the number of calls per possible midpoint. [Path parity](research/general/complexity/PARITY.md)
uses six to determine whether a layered graph has an odd number
of paths. [Deterministic reachability](research/general/complexity/ROUTE.md)
uses four when each vertex has at most one outgoing edge.

[Shared parity tests](research/general/complexity/MIX.md) now handle
arbitrary branching. They cut the leading term of log₂ time in half
at large sizes. Every graph with the same size and endpoints uses
the same masks. Choosing those masks is nonuniform and executing
the program is still quasipolynomial.

With [binary address tables](research/general/complexity/BINARY.md)
a small description can specify every cell of an exponentially long
row. Predicting one bit on this template is P-complete reading addresses
high bit first and PSPACE-complete reading low bit first. Both use one
Rule 30 orbit. [Ordinary prediction](research/general/complexity/README.md)
on explicit binary rows still has a gap between NC¹-hardness and P.

## Is Rule 30 universal?

**The question remains open.** A fixed eight-rule cyclic tag program
can simulate any two-counter program. We now know [one bit that signals
its halt](research/track/spool/forecast.md). At each rewrite, count the
selected letters from zero. Position 162,321 is high exactly once on
a halting run and never on a nonhalting run.

A [Rule 30 board](Rule30/TrackSpoolForecastReload.lean) uses that bit to
drive a stationary eight-cell alarm and displays the complete rewrite.
[Equal-length inputs](Rule30/TrackSpoolForecastSwitch.lean) can give
opposite answers. To repeat the operation, an external process still
reads the display, selects letters and loads a new board. **The missing
step is to make those transfers happen on one unedited Rule 30 orbit.**

A [five-input gate drives a repeating alarm](research/general/lamp_stop/BELL_EIGHTEEN.md).
Three fixed low inputs give NOR of the other two. Check for `1110110`
at sites −24 through −18 and a high at −8. When both inputs are low,
the first alarm occurs at tick 35 + 36n and repeats every 18 ticks.
For the other three inputs it never occurs. The installation sets n.
A [related 18-tick detector](Rule30/LampStopBorrowBellEighteenSample.lean)
works with any supplied rewrite of the eight-rule source. It sounds
on exactly the selected halting rewrite. Each rewrite still needs a
separate initial row.

A separate construction has a [stationary clock-break detector](Rule30/BobbinLogicTailBoundaryPulsePostLive.lean).
Check sites −795 through −771 each tick for `0000100101010000010101101`.
On the perpetual clock that word never appears. On a finite countdown
with parameter m it appears at tick 1,896m + 1,440. The backgrounds
are the same. [One initial cell](Rule30/BobbinLogicTailBoundaryPulsePostPair.lean)
can choose between the two. On a shifted clock we can also [force a
break](Rule30/BobbinLogicTailBoundaryPulsePostLate.lean) by lowering
one cell during a test run. Getting a universal computation to trigger
its own alarm is open.

A [generated letter](research/track/spool/spindle_watch_fifo_tap.md)
from a supplied command now drives a **two-slot queue** on the same
board. It can sustain a loop forever or let the queue empty. The
[Lean equivalence](Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapFixed.lean)
with source halting still ranges over separately supplied boards.
A [four-tick alarm](research/track/spool/spindle_axle.md) now reports
the selected letter at **site 0**. Watch for `0100` from tick zero.
A [moving register](research/track/spool/spindle_axle_dial.md) can
overwrite an operand in place, reread the resulting bit and pass it
on to [an endless stream of records](research/track/spool/spindle_axle_dial_stream.md).
For example, a fixed 2,644-cell western period makes a one-bit
oscillator. The oscillator travels west. The source program's next
unbounded queue still has to be supplied from outside.

**Five-rule Bobbin can evaluate [arbitrary NAND circuits with shared
gates](research/bobbin/logic_return/Processor.md)** from explicit binary
queues of polynomial length. True empties the queue. False reaches
a cycle that never empties. Predicting emptiness at a unary command
time is P-complete. This result concerns the cyclic tag system.
Its transfer to ordinary Rule 30 at polynomial cost is open.

[A two-symbol Turing tape](Rule30/BobbinLogicReturnCyclerTwinHalt.lean)
now runs on this five-rule source up to **any chosen step limit**.
One set of control words works across all finite input tapes.
After 244n + 91 whole sweeps, the third queue bit says whether the
machine halted by step n. The control words depend on the limit.
This sample needs an observer that tracks the source sweeps. We
still need an unbounded controller and a local Rule 30 alarm.

The **five-rule Bobbin program** can also [simulate a cyclic-tag
queue](research/bobbin/logic_return/Rack.md) for **any prescribed
finite number of updates**. In 32 sweeps it consumes a bit, retains
the rest of the queue and appends the selected data. Later updates
read the generated bits. The five-rule program still needs enough
control material for the requested number of updates. A
[self-reproducing sequence](research/bobbin/logic_return/Mirror.md)
grows a list of addresses, but each pass needs the right incoming
phase. This is an abstract queue result. Autonomous renewal and a
general physical halt signal remain open.

Two further experiments test how a result can control later work.
On the [eight-rule board](research/track/spool/spindle_axle_dial_meter_cycle.md),
zero tests feed one another and a two-bit register returns every 192
ticks while a pulse is pending. On the [abstract five-rule machine](research/bobbin/logic_return/Resonance.md),
two stored counts can select one of four programs, using two residues
modulo five per test. A [52-sweep rewrite](Rule30/BobbinLogicReturnSubstRampStep.lean)
also selects between two transformations of an arbitrary binary word.

The five-rule queue can also [rebuild a small controller from its own data](research/bobbin/logic_return/Resonance.md).
With 5n or 5n+1 high input bits, it picks a continuation and leaves
n or n+1 units. On the eight-rule side a [generated delay](research/track/spool/spindle_axle_dial_meter_beat.md)
drives repeated two-bit arithmetic. These are separate results. Neither
yet supplies all the feedback needed for a universal machine.

The [five-rule source](research/bobbin/logic_return/Uniform.md) can
now read a count one base-25 digit at a time. At each stage a single
queue bit can express any chosen test on the digits read so far. The
compiler needs the number of stages up front. A [different version](research/bobbin/logic_return/Boundary.md)
can divide repeatedly with an extra operation at the rear of the
queue. Connecting that operation to live head data is still open.

### Can Rule 30 compute every Boolean function?

**Yes, with copies of inputs.** The [variable-width lookup](research/general/lookup/SELECTOR.md)
stores a table of 2^k bits and an address of k bits. Each table bit
occupies one physical cell. The address has one copy per entry. All
remaining cells are constants. The result appears at a single site
after (396k + 660) × 2^k + 85 ticks. A [stationary version](Rule30/SelectorAlarm.lean)
reports a high entry exactly once at a fixed 193-cell detector.

For every k, a [single finite seed](Rule30/SelectorAtlas.lean)
displays all k-input Boolean functions on one output row, one per
region. The construction also [works on a ring](Rule30/SelectorCycle.lean).
This is unrestricted functional completeness in the terminology of
[Castronuovo, Dennunzio and Margara](https://arxiv.org/abs/2610.34096).
Whether one copy of each address bit suffices in every arity remains
open. A [sufficient condition](research/general/lookup/SINGLE_COPY.md)
is to find, for each width, one surrounding pattern that restores
arbitrary input bits and flips an extra low bit. The lookup with
copies has a predetermined runtime.

A [second compiler](Rule30/BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoolean.lean)
turns a Boolean formula into a sequence of five-state switches. Each
switch has a [separate cell](Rule30/BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoard.lean)
in the initial row. A switch can use the same input bit as another
switch. The output is a single Rule 30 cell. The padding between
switches can grow extremely quickly.

How fast could a lookup be? If each initial cell depends on at most
one table or address bit, [any single-cell lookup](Rule30/SelectorBounds.lean)
with k ≥ 1 needs at least (2^k + k) / 2 ticks. This bound treats the
table itself as input. For general Boolean cellular automata, two
[small examples](research/general/lookup/CDM_SPLIT.md) show how
repeating inputs or switching to a ring can change which functions
a seed can display.

### Can we turn Rule 30 into Rule 110 by grouping cells?

**No single labelling of disjoint blocks works on every row.**
For Rule 30 and [fifteen other rules](Rule30/CoarseSixteen.lean),
any such labelling whose future is determined by the current labels
must either retain every bit of information or give every block the
same label. The conclusion holds for any positive number of ticks
and any fixed shift of the block boundaries. A simulation that uses
only specially prepared rows remains possible.

The [complete classification](research/general/block_codes/SIXTEEN.md)
covers all 256 elementary rules. For each of the other 240, some block
of width m between two and nine admits a nonconstant binary label
that follows an elementary rule every m ticks. This includes labels
that always become zero after one update. [See the Lean proof.](Rule30/CoarseClassification.lean)
[Cappallo’s earlier proof](https://github.com/WolframInstitute/Rule30PrizeKit/pull/614)
covers Rule 30 at every width. His [six-symbol example](https://github.com/WolframInstitute/Rule30PrizeKit/pull/616)
shows that a restricted alphabet can carry a shift.

**Can we just restrict which rows are legal?** Try one blank and
one nonblank word of the same length, with at least two cells per word.
From a single high cell, [the shortest possible word](research/general/block_codes/BLANK_WIDTH.md)
at every positive tick t has exactly 2t+1 bits. The entire occupied
row must fit in one tile. For any seed with a leftmost high, all
bounded widths eventually fail, even if the word and alignment
change each time. Local windows, nonblank western backgrounds and
larger alphabets remain open.

Allowing [arbitrary gaps between disjoint copies](research/general/block_codes/COPIES.md)
admits exactly two shorter descriptions from a single high. At ticks
3 and 7 the whole row splits into copies of `11`. For t ≥ 17, the [exact test](Rule30/BlankCodeExactSpan.lean)
for whether any seed of span B can still give multiple copies is
2t ≤ B, with two extra ticks if B has remainder 2 modulo 3. A
32-cell seed can reach tick 18. No 33-cell seed can reach tick 17.
Only [two seed families](Rule30/BlankCodeTerminal.lean) reach any
tick t ≥ 17 with 2t > B.

### What can already run on one board?

* **Run a counter program.** A [finite instruction list](research/bobbin/relay/TWENTY_THREE_PAIR_TRIO_BRANCH.md)
  can shift an unbounded count or test for zero and write one of two
  constants. Try `assign(2,0), +1, −1, assign(0,1)`. Rule 30 takes
  0 → 2 → 3 → 2 → 1 and 3 → 0 → 1 → 0 → 0 on separate boards using
  the same commands. Afterward it reports zero on a moving line.
* **Reload a countdown.** A [physical test](research/general/grid_revisit/VISIT_QUAD_MEET_LOOP.md)
  chooses the entire next count, including a positive reload from zero.
  Any legal repeating program runs indefinitely. Its possible reloads
  come from the finite menu in that program.
* **Read one command bit per slot.** A [three-state register](research/bobbin/relay/TWENTY_THREE_PAIR_TRIO.md)
  takes a stream of individual raw bits. The counted version increments
  a pulse count depending on the updated state.
* **Repeat four instructions.** Choose any sequence of four holds
  or signed steps. [A two-bit register](research/track/spool/spindle_axle_dial_meter_turn_quart.md)
  reads one command every 12,288 ticks. The program rotates into
  place along with both new data bits and the direction.
* **Use a computed control.** A [countdown and an input bit](research/general/grid_revisit/VISIT_QUAD_MEET_NAND.md)
  drive a finite NAND program while a second count continues growing.
  In a separate construction [a ten-cell detector](research/general/lamp_stop/METER_STATION.md)
  at a fixed location reports a delayed OR or NAND. It stays silent
  forever on a false result.
* **Read a four-state controller.** Every 1,002 ticks [one cell](research/bobbin/relay/TWENTY_THREE_PAIR_DFA.md)
  reports whether the current state is zero. A compiled list of
  arbitrary four-state transitions supplies the program.
* **Let a generated bit control a write.** A [single pulse](research/track/spool/spindle_axle_dial_meter_turn_pulse.md)
  can make a moving two-bit counter hold or take its next signed step.
  Another [nine-cell controller](research/general/lamp_stop/METER_CHAIN.md)
  repeatedly lets one accumulator help steer a second. With a blank
  western tail [five of its wires](research/general/lamp_stop/METER_FIELD.md)
  are the first five digits of an unbounded counter.

* **Replace two bits together.** Choose [any of 256 updates](research/bobbin/relay/TWENTY_THREE_PAIR.md)
  at each step. Two cells at −18 and −9 supply the initial bits. Read
  the pair at neighboring sites after 70 ticks and every 504 ticks
  thereafter. The pair moves 243 sites west per instruction.
* **Let the data choose the operation.** Every 12,288 ticks a
  [three-bit register](research/general/lamp_stop/METER_OCTET.md)
  selects an operation on a two-bit accumulator. Seven neighboring
  cells carry the updated registers and control bits east. In a
  [second device](research/track/spool/spindle_axle_dial_meter_dual.md)
  a single generated bit steers both an eight-state cycle and a
  stationary program.
* **Select and rewrite four bits.** A [seven-bit register](research/general/grid_revisit/VISIT_QUAD.md)
  uses three command bits to control four data bits and returns
  after 32 commands. A [countdown](research/general/grid_revisit/VISIT_QUAD_PULSE.md)
  can release a new marker carrying C XOR (B AND H). A separate
  [two-instruction program](research/general/grid_revisit/VISIT_DUET.md)
  writes and rereads the same target 42 ticks apart.
* [Use the first overflow](research/general/lamp_stop/METER_OVERFLOW_WIRE.md)
  of a three-bit counter to choose a new program state. Generated
  commands steer the later work. The first counter keeps running.
* [Add and subtract one-cell operands](research/bobbin/relay/TWENTY_THREE_TALLY.md)
  on a shared clock. A [physical test](Rule30/BobbinRelayRailTwentyThreeParallelFieldWriteDecisionRun.lean)
  distinguishes zero, one and at least two, then returns a Boolean
  marker. That test consumes the count.
* **Write and reread forever.** A [moving register](research/general/grid_revisit/VISIT_CYCLE.md)
  on a fixed 20-cell eastern background repeats a carry operation.
  [The next two reads](Rule30/GridRevisitVisitDispatchReuse.lean) use
  its written high bit. Changing that one result changes the next
  increment. The sequence of operations is still fixed.
* [Choose any of 16 gates](research/general/grid_revisit/VISIT_COMMAND.md)
  on the low two bits of a sum. A [second layout](research/general/grid_revisit/VISIT_WRITE.md)
  toggles a freely chosen target and restores all five address cells.
  A [separate counter](research/bobbin/relay/TWENTY_THREE_WAKE.md) uses
  a computed contact to choose indefinite growth or zero.
* [Test running parity](research/general/lamp_stop/METER_LIVE.md).
  A site-zero alarm reports a condition on a supplied sequence of
  tests. An extra pulse from a single generated bit can silence it
  forever.

* [Compare two unsigned inputs](research/general/lamp_stop/METER_COMPARE.md)
  of any equal width. At site 0, the first of two eight-tick words
  tells which number is larger. Equal inputs stay silent forever.
  A separate [intersection detector](research/general/lamp_stop/METER_INTERSECT.md)
  reports the first shared one in two independently installed streams.
  Both tests work on one unedited orbit.
* [An arithmetic program](research/general/lamp_stop/METER_STATIONARY.md)
  can start at the nearest request and send its answer to a fixed site.
  A [moving detector](research/bobbin/relay/TWENTY_THREE_FENCE.md)
  watches every tick for a failed debit. A [generated zero test](research/general/grid_revisit/PULSE23_RESTART.md)
  can change a second count, consuming the first.
* [Two Boolean instructions](research/general/lamp_stop/QUINT_WAKE_MEET.md)
  run in sequence from two literal bits. The second uses the first
  result. At site 0 the word **10010001001** appears exactly when
  the final result is one. The same detector reports overflow for
  [binary addition](Rule30/LampStopQuintWakeRippleOutput.lean) at
  any chosen finite width. A [three-input adder](Rule30/LampStopQuintWakeRippleTotal.lean)
  can also feed its generated sum into the next addition as an
  initial carry. These operations have planned endpoints.

* [Three ticks at site 0](research/general/grid_revisit/CLOCK_BEAT_GATE.md)
  now give a physical threshold alarm. Watch for **101** from tick
  zero. It appears exactly when a legal finite program finishes at
  or below the chosen number. The [eight instructions](research/general/grid_revisit/CLOCK_RAIL_PARITY.md)
  operate on an unbounded counter with a writable parity bit. The
  threshold and program endpoint are chosen at initialization.
  On the [uncapped meter](research/general/grid_revisit/CLOCK_BEAT.md)
  every program reports. A nearby cell can give the second-lowest
  bit directly. Reading the complete result takes a timestamp.
* [Binary addition](research/bobbin/relay/TWENTY_THREE_RIPPLE.md)
  now runs at any finite width. Each stage receives a live carry
  from the preceding stage and supplies the next in 12 ticks. A
  repeating continuation can carry the last bit forever. Reusing
  the generated sums as operands in later rounds is still open.
* A [two-slot queue](research/track/spool/spindle_watch_fifo.md)
  can execute a cyclic tag program indefinitely if its tape fits.
  In the loop `1 → 01 → 1`, the next instruction consumes the
  generated second bit. In a separate diagnostic, flipping that
  bit makes the queue empty. Larger tapes need more storage.
* [Eight ticks at one fixed cell](research/general/grid_revisit/CLOCK_VERTICAL.md)
  can report a counter result. Watch site −6 for **01101101**. In
  [a finite arithmetic program](research/general/grid_revisit/CLOCK_RAIL_COUNTER.md)
  with live tests, the word appears exactly when the final count is
  zero. A test can start new arithmetic from its answer, discarding
  the old count. Every shorter word occurs on this 713-cell background.
  A [mixed program](Rule30/LampStopQuintRailAlarm.lean) can also
  pass answers between the counter and five-state Boolean register.
  The commands and location of the final test are set at initialization.
* [A parallel array](Rule30/BobbinRelayRailTwentyThreeParallelTable.lean)
  holds two private bits per 372 cells and shares a third input.
  Every three-input Boolean function appears somewhere on each tile
  in a common 14-tick window for any finite prefix. This includes
  [full-adder sum and carry](Rule30/BobbinRelayRailTwentyThreeParallelAdder.lean).
  The wait for that window can be enormous. A [separate relay](Rule30/BobbinRelayRailTwentyThreeParallelRippleBridge.lean)
  passes a generated carry into a chain of 20-cell stages.
* In [a clocked memory array](research/bobbin/relay/TWENTY_THREE_WATCH.md),
  a single initial switch can keep a
  nine-cell window quiet forever or make it report repeatedly after an
  arbitrarily long delay. At the first break the window also gives the
  current bit and phase. It moves right one site per tick.
* A [fixed detector](Rule30/GridRevisitClockRailAlarm.lean) stays quiet
  when two adjacent inputs are low. One high launches a signal. Two
  highs delay its arrival. The AND cell generated on tick 27 controls
  this difference. We still need an unbounded program to drive the launch.
* For every encoded two-counter input, a [single Rule 30 board](Rule30/TrackSpoolSpindleReelRankFixed.lean)
  matches **96 sweeps of the fixed eight-rule program**. Sweeps 48
  and 96 complete successive controller commands. These are substeps
  of the counter interpreter. The layout uses the initial symbol count.
  A [gate on two generated letters](research/track/spool/spindle_duet.md)
  can supply the first command. A reader still assembles the occupied
  records across ticks. A [one-letter circuit](research/track/spool/spindle_thread.md)
  can already return a generated letter through a gate program forever.
  A [running register](research/track/spool/spindle_watch.md) combines
  a waiting bit with an incoming letter and feeds the result to a real
  command. [Two live bits](research/track/spool/spindle_watch_four.md)
  now take turns controlling each other forever. A packet can also
  [keep a third signal](research/track/spool/spindle_watch_rail.md)
  until a later instruction consumes it. The full interpreter needs
  that return for a changing queue of letters.
* A [four-bit counter](research/general/grid_revisit/ROTOR_GATE.md)
  generates a zero signal that toggles its high bit. A [stationary
  detector](Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStation.lean)
  can report an underflow on a lap chosen at setup. To detect a halt
  we would need the program to choose when to send the signal.
* The [five-state register](research/general/lamp_stop/QUINT.md)
  supports all 3,125 state maps. It can run [any five-state deterministic
  automaton](Rule30/LampStopQuintMergeDFA.lean) on a preloaded word or
  [connect two Boolean formulas](research/general/lamp_stop/QUINT_FORMULA.md)
  through one cell. A separate [feedback loop](Rule30/LampStopQuintWireLoop.lean)
  generates each new command from a stored bit and the next supplied
  operand. It keeps one bit of working memory.
* [Two physical tests](research/bobbin/relay/TWIN_TWICE.md) can
  distinguish a rear count of zero, one or at least two. The answer
  controls how much of the front count reaches the output. Both tests
  use fixed sites. The output moves and its length takes an external
  reader to measure. Repeating the tests on updated counts remains open.
* A [stationary register](research/general/lamp_stop/WRITE.md) runs
  **HOLD, FLIP, CLEAR, SET and READ**. A physical carry or borrow at
  site −19 lets it add and subtract words of arbitrary width. The
  installer combines each pair of operand digits into one command.
  A [generated zero test](Rule30/GridRevisitPhaseForkWakeShieldFinite.lean)
  can start a HOLD, FLIP and READ program. The same 28-cell detector
  covers setup, every high READ and the infinite continuation.
  Every finite program fits between fixed periodic backgrounds.
* A [live counter](research/bobbin/relay/TWIN_GUARD.md) can increment,
  decrement and hold without a fixed bound. Its first attempt to
  decrement zero produces a high at a moving cell. With m increments,
  n decrements and holds forever, the signal appears exactly when
  **m < n**. No finite-state machine reading the command stream once
  can do this for every m and n. The commands are supplied in advance.
* [Word tests and Boolean instructions](research/general/lamp_stop/CHAIN.md)
  share a one-bit register. It can [choose addition or subtraction](Rule30/LampStopBorrowSignedInstruction.lean)
  on an arbitrary binary word. In a finite program, a fixed 193-site
  detector matches exactly once for a true result and never for false.
  A [different installation](Rule30/GridRevisitPhaseForkWakeSubtractRoundOrbit.lean)
  repeats a fixed program forever, carrying the new register bit
  between laps. Its operands repeat. We still need growing storage
  and a halt signal independent of a preset end date.
* For **any cyclic tag program and finite input**, a
  [single row](Rule30/TrackSpoolQuotientDelaySpreadQueue.lean) shows
  every enable bit and payload after one full sweep. A moving eight-cell
  marker identifies the row without a timer. The reader still samples
  widely separated cells and joins the enabled payloads in order.
* A [five-command example](research/track/spool/quotient_trail.md)
  writes **three conditional appends** after the sweep. Nineteen ticks
  after the marker, three previously blank cells hold a compacted run
  of ones. The next letter and an arbitrary suffix are visible. One
  tick later the new output controls a flip on that letter. This table
  cannot grow its queue. The proof uses extremely large spacings.
  A [fourth command](research/track/spool/quotient_pair.md) on
  inputs of the form `0 b 0 d w` combines a newly written bit with
  the next head. Two adjacent cells give the sum b + d.
* A [different timing circuit](research/track/spool/quotient_charge.md)
  stores a conditional 1 and then a conditional 0 in a traveling delay.
  A [local pattern](Rule30/TrackSpoolQuotientDelayPaceChargeSignSource.lean)
  locates both writes. A [longer run](research/track/spool/quotient_triple.md)
  reaches three write events and the fourth head when present.
  Recovering the whole queue still takes timing arithmetic.
* The [conditional counter](Rule30/GridRevisitPhaseForkCounterOrbit.lean)
  carries an arbitrary natural number and its zero flag through any
  number of installed instructions. The flag selects an operand and
  the updated count goes on to the next instruction. Each branch can
  hold or increment. This counter still needs a decrement that
  restores the zero flag when the value falls from one to zero.
* A separate [serial circuit](research/general/lamp_stop/DOUBLE_BORROW.md)
  performs **two conditional decrements** at any finite bit width.
  A [nine-pair version](Rule30/LampStopBorrowTripleRead.lean) does
  three. An [arriving command](Rule30/GridRevisitPhaseForkWakeSubtractTests.lean)
  controls tests for zero and one on any positive-width input.
  A [two-bit register](research/general/grid_revisit/SUBTRACT.md)
  decrements every 272 ticks forever or accepts a delayed conditional
  command. Combining arbitrary width with indefinite reuse is open.
* A [paired register](research/bobbin/relay/TWIN.md) supports independent
  changes to two counts. Its zero observations occur on a schedule.
  Using them to choose the next operation while keeping both counts
  available is a separate problem.

### Other routes to universality

* The [five-rule source](research/bobbin/logic_return/Switch.md)
  can apply any finite list of Boolean gates and empty its queue
  exactly on a true result. A separate Rule 30 compiler for the
  same list produces a stationary alarm with that verdict. Both
  compilers take the instructions in advance.
* A [five-rule stack operation](research/bobbin/logic_return/Base25.md)
  consumes a bit and selects the next program in 45 sweeps. Its
  unary encoding uses powers of 25. The controller still needs
  a way to regenerate its own instructions indefinitely.
* The [five-rule Bobbin compiler](Rule30/BobbinLogicReturnCallsTag.lean#L78)
  handles **any cyclic-tag program up to a chosen step limit**.
  Each instruction takes twelve source sweeps. The compiler uses the
  input length and limit without reading the input bits. Removing the
  limit requires [renewing the control words](Rule30/BobbinLogicReturnCallsDriver.lean).
  A [search for a reusable controller](research/bobbin/logic_return/Fold.md)
  now reduces one proposed construction to a test of a single finite
  word. Finding a passing word for a universal program and realizing
  the construction physically are both open.
* A [Rule 30 counter with a stored bit](research/bobbin/relay/GROWTH.md)
  supports [36 update tables](Rule30/BobbinRelayRailFifteenBranchPickFlipTable.lean).
  One bit controls the next bit and a signed unit change. A separate
  [zero test](Rule30/BobbinRelayRailFifteenBranchPickFlipReset.lean)
  can control a fresh count, but clears the previous one. Reporting
  the value uses scheduled observations.
* [Meter](Rule30/LampStopOctaveMeterSelect.lean#L81) has a fixed
  536-cell detector. A request selects a starting count and a finite
  command list changes it. The detector fires exactly for a positive
  final value. Without a request it stays silent forever.

Other boards isolate specific parts of the two-counter simulation.

* [Octave](research/general/lamp_stop/OCTAVE.md) reads the starting
  counters in binary and reports whether **any three consecutive
  instructions** reach a stop. It retains the branch decisions needed
  for this test. The two full updated numbers still need to be preserved.
* A [two-division board](research/track/spool/quotient.md) passes a
  generated high to the next output and the stationary detector. Erasing
  that cell in a diagnostic run changes both. The board covers a specific
  pair of decrement instructions.
* A [scripted counter](research/bobbin/relay/FIFTEEN.md) executes
  increment, hold and guarded decrement on one schedule, preserving
  every unread order. Its count has no fixed limit. The zero test is
  visible at a moving site and the orders are installed in advance.

The [Twin board](research/track/spool/twins.md) exposes the full queues. One Rule 30 run displays the full tapes after two
consecutive counter instructions. A stationary alarm tests the second
destination using its own copy of the input. It can fire before the
first tape display returns. A generated bit on the display side
[controls the second moving decision](Rule30/TrackSpoolDuoPathWitness.lean).
We still need a repeatable transfer from the updated tape to both
the next instruction and the detector.

Separate memory experiments [fetch a bit and its instruction at a
computed address](research/general/grid_revisit/INDIRECT.md) and
[reuse generated operands](research/general/ring_scan/RELEASE.md).
[Replay two linked gates](research/general/ring_scan/LINK.md) to see
how a single stored bit changes the next result.

A [separate reader](Rule30/TrackPairReadSnapshotTheorem.lean#L69)
checks a proposed history using the width of one row. A
[control using Rule 60](research/general/rule60_control/README.md)
shows why the reader’s work matters.

A smaller eight-rule program with payload `0101` has a
[recurring physical alarm](research/general/lamp_stop/SHUTTLE.md)
on a mixed-input family. Lean now [decides its halting problem](research/track/spool/settle.md)
for every Weave input at phase 0 or 4. That rules out a universal
halting reduction to these starts. The [current research checkpoint](research/project/handoff/december21.md)
tracks the larger source, the five-rule controller and a
[stationary zero alarm](research/general/lamp_stop/CARRIER29_RIM_DUET.md)
that leaves its countdown running. The next step is to use the
same decision to start another operation.

[Compare the constructions](guide/universality.md#where-does-the-computation-happen) ·
[Examine the reader](https://rule30.computer/#simulator?computer=eight&study=current-row) ·
[Check the limits on short signals](research/track/snapshot_cook/README.md)

## Run a program

Choose a computer from the selector at the top of the simulator. Each
example has playback controls and a shareable link.

| Computer | Try this | Where the work happens |
| --- | --- | --- |
| [Simple computer · 2 bits](https://rule30.computer/#simulator) | Chain [16 Boolean instructions](https://rule30.computer/#simulator?op=7&ab=11) on two bits. | Rule 30 updates a register with four possible states. |
| [Ternary computer · 2 trits](https://rule30.computer/#simulator?computer=trits) | Move, branch, copy, add and count. | Rule 30 updates two registers holding 0, 1 or 2. |
| [Cyclic tag system · 5 rules](https://rule30.computer/#simulator?computer=bobbin) | Compare [16 gates](https://rule30.computer/#simulator?computer=bobbin&run=loop00&k=364) or follow [a generated bit](https://rule30.computer/#simulator?computer=bobbin&study=feedback). | Prepared families have fixed physical alarms. General queue playback uses an external reader. |
| [Cyclic tag system · 8 rules](https://rule30.computer/#simulator?computer=eight) | Try [queue growth](https://rule30.computer/#simulator?computer=eight&run=grow) or [Collatz steps](https://rule30.computer/#simulator?computer=eight&run=collatz). | In assisted playback, the cells carry readable patterns. The browser maintains the queue of addresses and selects the next command. |
| [Two-counter computer](https://rule30.computer/#simulator?computer=universal) | Step through a [compiled program](https://rule30.computer/#simulator?computer=universal&example=transfer&step=7&pop=591) or inspect a [direct transfer](https://rule30.computer/#simulator?computer=universal&study=transfer). | Compiled runs use the assisted queue. A separate physical experiment returns one bit reliably and transfers a finite set of digits. |

[Follow the compiler and the halt experiments](guide/computations.md) ·
[Explore Rule 110 simulations](https://rule30.computer/#circuits?category=simulation)

## Reading guide

[*Programming Rule 30*](https://rule30.computer/rule30-computer.pdf) by
Aleksey Skryl and Astra 6.3 covers 21 chapters. Use the
[contents](https://rule30.computer/rule30-computer.pdf#page=3) to jump
to a chapter or the [reading guide](guide/README.md) to find a runnable example.

| Book part | What to look for | Further reading |
| --- | --- | --- |
| [I. Machines](https://rule30.computer/rule30-computer.pdf#page=5) | From a two-bit register to queues and counters. | [Programs](guide/programs.md) |
| [II. Circuits](https://rule30.computer/rule30-computer.pdf#page=23) | How a result returns to a gate, selects an address or changes a count. | [Circuit directory](guide/circuits.md) |
| [III. Structures](https://rule30.computer/rule30-computer.pdf#page=143) | An illustrated guide to 208 patterns and their roles in running machines. | [Structure dictionary](guide/structures.md) |
| [IV. Universality approaches](https://rule30.computer/rule30-computer.pdf#page=250) | Six approaches, the cost of an external reader and limits on local alarms. | [Proof status](guide/universality.md) |

<a name="what-is-proved"></a>

[What is proved](guide/proofs.md) · [Original research plan](research/project/proof_plan/README.md)

## Research directory

| Directory | Start here |
| --- | --- |
| [research](research/README.md) | Browse studies by topic, with scripts next to their notes. Read the [handoff](research/project/handoff/README.md) for current limitations. |
| [Rule30](Rule30/README.md) | Find the Lean statement behind a claim. |
| [guide](guide/README.md) | Follow a worked example or [build locally](guide/build.md). |
| [paper](paper/README.md) | Edit and reproduce the book and its diagrams. |
| [docs](docs/) | Run the [interactive site](https://rule30.computer/) served by GitHub Pages. |
| [native](native/README.md) | Build the C++ search programs and trajectory samplers. |
| [scripts](scripts/README.md) | Rebuild shared datasets, proof certificates and the offline site. |
| [results](results/README.md) | Inspect the saved measurements and how to reproduce them. |
| [tests](tests/README.md) | Run Python, C++, Lean and browser checks. |
| [wip](wip/README.md) | Consult earlier experiments and dated checkpoints for historical context. |

## Quick start

For offline use, extract the [offline lab](https://rule30.computer/rule30-lab.zip)
and open the HTML file. To serve a checkout, run the following command at
the repository root and open [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

With Python 3.10 or later, compare a small physical trace with its reference
queue. This example empties at tick 12. The second command locates the study, its source code and its tests.

```sh
python3 -m research rule30 000
python3 -m research.catalog --find rule30
```

[Search for circuits](guide/search.md) · [Audit the Lean proofs](tests/Audit.lean) ·
[Rebuild the book](paper/README.md)
