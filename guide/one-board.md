# What can already run on one board?

[Project overview](../README.md) · [Reading guide](README.md) · [Research priorities](../research/project/handoff/december25.md)

Each link leads to a construction or its Lean statement. The program may specify a finite list of commands in advance. Check which later operations depend on earlier results and how the answer is read.

[Counters and arithmetic](#counters-and-arithmetic) · [Instructions and feedback](#instructions-and-feedback) · [Registers and queues](#registers-and-queues) · [Fixed detectors](#fixed-detectors)

The [signed counter](../research/bobbin/relay/TWIN_GATED_RUN.md) preserves the count and its marker at every legal step. A [separate test of two decisions](../research/general/lamp_stop/CARRIER29_RIM_DUET_TREE.md) reaches any of four leaves at one receiver in native replays. Combining a reusable controller with unbounded writable memory remains open.

## Counters and arithmetic

* **Run a counter program.** A [finite instruction list](../research/bobbin/relay/TWENTY_THREE_PAIR_TRIO_BRANCH.md)
  can shift an unbounded count or test for zero and write one of two
  constants. Try `assign(2,0), +1, −1, assign(0,1)`. Rule 30 takes
  0 → 2 → 3 → 2 → 1 and 3 → 0 → 1 → 0 → 0 on separate boards using
  the same commands. Afterward it reports zero on a moving line.
* **Reload a countdown.** A [physical test](../research/general/grid_revisit/VISIT_QUAD_MEET_LOOP.md)
  chooses the entire next count, including a positive reload from zero.
  Any legal repeating program runs indefinitely. Its possible reloads
  come from the finite menu in that program.
* **Use a computed control.** A [countdown and an input bit](../research/general/grid_revisit/VISIT_QUAD_MEET_NAND.md)
  drive a finite NAND program while a second count continues growing.
  In a separate construction [a ten-cell detector](../research/general/lamp_stop/METER_STATION.md)
  at a fixed location reports a delayed OR or NAND. It stays silent
  forever on a false result.
* [Use the first overflow](../research/general/lamp_stop/METER_OVERFLOW_WIRE.md)
  of a three-bit counter to choose a new program state. Generated
  commands steer the later work. The first counter keeps running.
* [Add and subtract one-cell operands](../research/bobbin/relay/TWENTY_THREE_TALLY.md)
  on a shared clock. A [physical test](../Rule30/BobbinRelayRailTwentyThreeParallelFieldWriteDecisionRun.lean)
  distinguishes zero, one and at least two, then returns a Boolean
  marker. That test consumes the count.
* [Test running parity](../research/general/lamp_stop/METER_LIVE.md).
  A site-zero alarm reports a condition on a supplied sequence of
  tests. An extra pulse from a single generated bit can silence it
  forever.
* [Compare two unsigned inputs](../research/general/lamp_stop/METER_COMPARE.md)
  of any equal width. At site 0, the first of two eight-tick words
  tells which number is larger. Equal inputs stay silent forever.
  A separate [intersection detector](../research/general/lamp_stop/METER_INTERSECT.md)
  reports the first shared one in two independently installed streams.
  Both tests work on one unedited orbit.
* [An arithmetic program](../research/general/lamp_stop/METER_STATIONARY.md)
  can start at the nearest request and send its answer to a fixed site.
  A [moving detector](../research/bobbin/relay/TWENTY_THREE_FENCE.md)
  watches every tick for a failed debit. A [generated zero test](../research/general/grid_revisit/PULSE23_RESTART.md)
  can change a second count, consuming the first.
* [Binary addition](../research/bobbin/relay/TWENTY_THREE_RIPPLE.md)
  now runs at any finite width. Each stage receives a live carry
  from the preceding stage and supplies the next in 12 ticks. A
  repeating continuation can carry the last bit forever. Reusing
  the generated sums as operands in later rounds is still open.
* [Two physical tests](../research/bobbin/relay/TWIN_TWICE.md) can
  distinguish a rear count of zero, one or at least two. The answer
  controls how much of the front count reaches the output. Both tests
  use fixed sites. The output moves and its length takes an external
  reader to measure. Repeating the tests on updated counts remains open.
* A [live counter](../research/bobbin/relay/TWIN_GUARD.md) can increment,
  decrement and hold without a fixed bound. Its first attempt to
  decrement zero produces a high at a moving cell. With m increments,
  n decrements and holds forever, the signal appears exactly when
  **m < n**. No finite-state machine reading the command stream once
  can do this for every m and n. The commands are supplied in advance.
* The [conditional counter](../Rule30/GridRevisitPhaseForkCounterOrbit.lean)
  carries an arbitrary natural number and its zero flag through any
  number of installed instructions. The flag selects an operand and
  the updated count goes on to the next instruction. Each branch can
  hold or increment. This counter still needs a decrement that
  restores the zero flag when the value falls from one to zero.
* A separate [serial circuit](../research/general/lamp_stop/DOUBLE_BORROW.md)
  performs **two conditional decrements** at any finite bit width.
  A [nine-pair version](../Rule30/LampStopBorrowTripleRead.lean) does
  three. An [arriving command](../Rule30/GridRevisitPhaseForkWakeSubtractTests.lean)
  controls tests for zero and one on any positive-width input.
  A [two-bit register](../research/general/grid_revisit/SUBTRACT.md)
  decrements every 272 ticks forever or accepts a delayed conditional
  command. Combining arbitrary width with indefinite reuse is open.
* A [paired register](../research/bobbin/relay/TWIN.md) supports independent
  changes to two counts. Its zero observations occur on a schedule.
  Using them to choose the next operation while keeping both counts
  available is a separate problem.

## Instructions and feedback

* **Read one command bit per slot.** A [three-state register](../research/bobbin/relay/TWENTY_THREE_PAIR_TRIO.md)
  takes a stream of individual raw bits. The counted version increments
  a pulse count depending on the updated state.
* **Repeat four instructions.** Choose any sequence of four holds
  or signed steps. [A two-bit register](../research/track/spool/spindle_axle_dial_meter_turn_quart.md)
  reads one command every 12,288 ticks. The program rotates into
  place along with both new data bits and the direction.
* **Read a four-state controller.** Every 1,002 ticks [one cell](../research/bobbin/relay/TWENTY_THREE_PAIR_DFA.md)
  reports whether the current state is zero. A compiled list of
  arbitrary four-state transitions supplies the program.
* **Replace two bits together.** Choose [any of 256 updates](../research/bobbin/relay/TWENTY_THREE_PAIR.md)
  at each step. Two cells at −18 and −9 supply the initial bits. Read
  the pair at neighboring sites after 70 ticks and every 504 ticks
  thereafter. The pair moves 243 sites west per instruction.
* **Let the data choose the operation.** Every 12,288 ticks a
  [three-bit register](../research/general/lamp_stop/METER_OCTET.md)
  selects an operation on a two-bit accumulator. Seven neighboring
  cells carry the updated registers and control bits east. In a
  [second device](../research/track/spool/spindle_axle_dial_meter_dual.md)
  a single generated bit steers both an eight-state cycle and a
  stationary program.
* **Select and rewrite four bits.** A [seven-bit register](../research/general/grid_revisit/VISIT_QUAD.md)
  uses three command bits to control four data bits and returns
  after 32 commands. A [countdown](../research/general/grid_revisit/VISIT_QUAD_PULSE.md)
  can release a new marker carrying C XOR (B AND H). A separate
  [two-instruction program](../research/general/grid_revisit/VISIT_DUET.md)
  writes and rereads the same target 42 ticks apart.
* [Choose any of 16 gates](../research/general/grid_revisit/VISIT_COMMAND.md)
  on the low two bits of a sum. A [second layout](../research/general/grid_revisit/VISIT_WRITE.md)
  toggles a freely chosen target and restores all five address cells.
  A [separate counter](../research/bobbin/relay/TWENTY_THREE_WAKE.md) uses
  a computed contact to choose indefinite growth or zero.
* [Two Boolean instructions](../research/general/lamp_stop/QUINT_WAKE_MEET.md)
  run in sequence from two literal bits. The second uses the first
  result. At site 0 the word **10010001001** appears exactly when
  the final result is one. The same detector reports overflow for
  [binary addition](../Rule30/LampStopQuintWakeRippleOutput.lean) at
  any chosen finite width. A [three-input adder](../Rule30/LampStopQuintWakeRippleTotal.lean)
  can also feed its generated sum into the next addition as an
  initial carry. These operations have planned endpoints.
* A [four-bit counter](../research/general/grid_revisit/ROTOR_GATE.md)
  generates a zero signal that toggles its high bit. A [stationary
  detector](../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStation.lean)
  can report an underflow on a lap chosen at setup. To detect a halt
  we would need the program to choose when to send the signal.
* The [five-state register](../research/general/lamp_stop/QUINT.md)
  supports all 3,125 state maps. It can run [any five-state deterministic
  automaton](../Rule30/LampStopQuintMergeDFA.lean) on a preloaded word or
  [connect two Boolean formulas](../research/general/lamp_stop/QUINT_FORMULA.md)
  through one cell. A separate [feedback loop](../Rule30/LampStopQuintWireLoop.lean)
  generates each new command from a stored bit and the next supplied
  operand. It keeps one bit of working memory.
* [Word tests and Boolean instructions](../research/general/lamp_stop/CHAIN.md)
  share a one-bit register. It can [choose addition or subtraction](../Rule30/LampStopBorrowSignedInstruction.lean)
  on an arbitrary binary word. In a finite program, a fixed 193-site
  detector matches exactly once for a true result and never for false.
  A [different installation](../Rule30/GridRevisitPhaseForkWakeSubtractRoundOrbit.lean)
  repeats a fixed program forever, carrying the new register bit
  between laps. Its operands repeat. We still need growing storage
  and a halt signal independent of a preset end date.

## Registers and queues

* **Let a generated bit control a write.** A [single pulse](../research/track/spool/spindle_axle_dial_meter_turn_pulse.md)
  can make a moving two-bit counter hold or take its next signed step.
  Another [nine-cell controller](../research/general/lamp_stop/METER_CHAIN.md)
  repeatedly lets one accumulator help steer a second. With a blank
  western tail [five of its wires](../research/general/lamp_stop/METER_FIELD.md)
  are the first five digits of an unbounded counter.
* **Write and reread forever.** A [moving register](../research/general/grid_revisit/VISIT_CYCLE.md)
  on a fixed 20-cell eastern background repeats a carry operation.
  [The next two reads](../Rule30/GridRevisitVisitDispatchReuse.lean) use
  its written high bit. Changing that one result changes the next
  increment. The sequence of operations is still fixed.
* A [two-slot queue](../research/track/spool/spindle_watch_fifo.md)
  can execute a cyclic tag program indefinitely if its tape fits.
  In the loop `1 → 01 → 1`, the next instruction consumes the
  generated second bit. In a separate diagnostic, flipping that
  bit makes the queue empty. Larger tapes need more storage.
* [A parallel array](../Rule30/BobbinRelayRailTwentyThreeParallelTable.lean)
  holds two private bits per 372 cells and shares a third input.
  Every three-input Boolean function appears somewhere on each tile
  in a common 14-tick window for any finite prefix. This includes
  [full-adder sum and carry](../Rule30/BobbinRelayRailTwentyThreeParallelAdder.lean).
  The wait for that window can be enormous. A [separate relay](../Rule30/BobbinRelayRailTwentyThreeParallelRippleBridge.lean)
  passes a generated carry into a chain of 20-cell stages.
* In [a clocked memory array](../research/bobbin/relay/TWENTY_THREE_WATCH.md),
  a single initial switch can keep a
  nine-cell window quiet forever or make it report repeatedly after an
  arbitrarily long delay. At the first break the window also gives the
  current bit and phase. It moves right one site per tick.
* For every encoded two-counter input, a [single Rule 30 board](../Rule30/TrackSpoolSpindleReelRankFixed.lean)
  matches **96 sweeps of the fixed eight-rule program**. Sweeps 48
  and 96 complete successive controller commands. These are substeps
  of the counter interpreter. The layout uses the initial symbol count.
  A [gate on two generated letters](../research/track/spool/spindle_duet.md)
  can supply the first command. A reader still assembles the occupied
  records across ticks. A [one-letter circuit](../research/track/spool/spindle_thread.md)
  can already return a generated letter through a gate program forever.
  A [running register](../research/track/spool/spindle_watch.md) combines
  a waiting bit with an incoming letter and feeds the result to a real
  command. [Two live bits](../research/track/spool/spindle_watch_four.md)
  now take turns controlling each other forever. A packet can also
  [keep a third signal](../research/track/spool/spindle_watch_rail.md)
  until a later instruction consumes it. The full interpreter needs
  that return for a changing queue of letters.
* A [stationary register](../research/general/lamp_stop/WRITE.md) runs
  **HOLD, FLIP, CLEAR, SET and READ**. A physical carry or borrow at
  site −19 lets it add and subtract words of arbitrary width. The
  installer combines each pair of operand digits into one command.
  A [generated zero test](../Rule30/GridRevisitPhaseForkWakeShieldFinite.lean)
  can start a HOLD, FLIP and READ program. The same 28-cell detector
  covers setup, every high READ and the infinite continuation.
  Every finite program fits between fixed periodic backgrounds.
* For **any cyclic tag program and finite input**, a
  [single row](../Rule30/TrackSpoolQuotientDelaySpreadQueue.lean) shows
  every enable bit and payload after one full sweep. A moving eight-cell
  marker identifies the row without a timer. The reader still samples
  widely separated cells and joins the enabled payloads in order.
* A [five-command example](../research/track/spool/quotient_trail.md)
  writes **three conditional appends** after the sweep. Nineteen ticks
  after the marker, three previously blank cells hold a compacted run
  of ones. The next letter and an arbitrary suffix are visible. One
  tick later the new output controls a flip on that letter. This table
  cannot grow its queue. The proof uses extremely large spacings.
  A [fourth command](../research/track/spool/quotient_pair.md) on
  inputs of the form `0 b 0 d w` combines a newly written bit with
  the next head. Two adjacent cells give the sum b + d.
* A [different timing circuit](../research/track/spool/quotient_charge.md)
  stores a conditional 1 and then a conditional 0 in a traveling delay.
  A [local pattern](../Rule30/TrackSpoolQuotientDelayPaceChargeSignSource.lean)
  locates both writes. A [longer run](../research/track/spool/quotient_triple.md)
  reaches three write events and the fourth head when present.
  Recovering the whole queue still takes timing arithmetic.

## Fixed detectors

* [Three ticks at site 0](../research/general/grid_revisit/CLOCK_BEAT_GATE.md)
  now give a physical threshold alarm. Watch for **101** from tick
  zero. It appears exactly when a legal finite program finishes at
  or below the chosen number. The [eight instructions](../research/general/grid_revisit/CLOCK_RAIL_PARITY.md)
  operate on an unbounded counter with a writable parity bit. The
  threshold and program endpoint are chosen at initialization.
  On the [uncapped meter](../research/general/grid_revisit/CLOCK_BEAT.md)
  every program reports. A nearby cell can give the second-lowest
  bit directly. Reading the complete result takes a timestamp.
* [Eight ticks at one fixed cell](../research/general/grid_revisit/CLOCK_VERTICAL.md)
  can report a counter result. Watch site −6 for **01101101**. In
  [a finite arithmetic program](../research/general/grid_revisit/CLOCK_RAIL_COUNTER.md)
  with live tests, the word appears exactly when the final count is
  zero. A test can start new arithmetic from its answer, discarding
  the old count. Every shorter word occurs on this 713-cell background.
  A [mixed program](../Rule30/LampStopQuintRailAlarm.lean) can also
  pass answers between the counter and five-state Boolean register.
  The commands and location of the final test are set at initialization.
* A [fixed detector](../Rule30/GridRevisitClockRailAlarm.lean) stays quiet
  when two adjacent inputs are low. One high launches a signal. Two
  highs delay its arrival. The AND cell generated on tick 27 controls
  this difference. We still need an unbounded program to drive the launch.
