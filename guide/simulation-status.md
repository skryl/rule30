# Programs, queues and the halt signal

[Project overview](../README.md) · [Reading guide](README.md) · [Research priorities](../research/project/handoff/december25.md)

The [universality guide](universality.md) compares the approaches. Here the question is which steps the Rule 30 cells perform on one row and where an external reader or another program takes over.

## The eight-rule program

**The question remains open.** A fixed eight-rule cyclic tag program
can simulate any two-counter program. We now know [one bit that signals
its halt](../research/track/spool/forecast.md). At each rewrite, count the
selected letters from zero. Position 162,321 is high exactly once on
a halting run and never on a nonhalting run.

A [Rule 30 board](../Rule30/TrackSpoolForecastReload.lean) uses that bit to
drive a stationary eight-cell alarm and displays the complete rewrite.
[Equal-length inputs](../Rule30/TrackSpoolForecastSwitch.lean) can give
opposite answers. To repeat the operation, an external process still
reads the display, selects letters and loads a new board. **The missing
step is to make those transfers happen on one unedited Rule 30 orbit.**

## What a stationary detector can report

A [five-input gate drives a repeating alarm](../research/general/lamp_stop/BELL_EIGHTEEN.md).
Three fixed low inputs give NOR of the other two. Check for `1110110`
at sites −24 through −18 and a high at −8. When both inputs are low,
the first alarm occurs at tick 35 + 36n and repeats every 18 ticks.
For the other three inputs it never occurs. The installation sets n.
A [related 18-tick detector](../Rule30/LampStopBorrowBellEighteenSample.lean)
works with any supplied rewrite of the eight-rule source. It sounds
on exactly the selected halting rewrite. Each rewrite still needs a
separate initial row.

A separate construction has a [stationary clock-break detector](../Rule30/BobbinLogicTailBoundaryPulsePostLive.lean).
Check sites −795 through −771 each tick for `0000100101010000010101101`.
On the perpetual clock that word never appears. On a finite countdown
with parameter m it appears at tick 1,896m + 1,440. The backgrounds
are the same. [One initial cell](../Rule30/BobbinLogicTailBoundaryPulsePostPair.lean)
can choose between the two. On a shifted clock we can also [force a
break](../Rule30/BobbinLogicTailBoundaryPulsePostLate.lean) by lowering
one cell during a test run. Getting a universal computation to trigger
its own alarm is open.

## How much memory do the programs control?

A [generated letter](../research/track/spool/spindle_watch_fifo_tap.md)
from a supplied command now drives a **two-slot queue** on the same
board. It can sustain a loop forever or let the queue empty. The
[Lean equivalence](../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapFixed.lean)
with source halting still ranges over separately supplied boards.
A [four-tick alarm](../research/track/spool/spindle_axle.md) now reports
the selected letter at **site 0**. Watch for `0100` from tick zero.
A [moving register](../research/track/spool/spindle_axle_dial.md) can
overwrite an operand in place, reread the resulting bit and pass it
on to [an endless stream of records](../research/track/spool/spindle_axle_dial_stream.md).
For example, a fixed 2,644-cell western period makes a one-bit
oscillator. The oscillator travels west. The source program's next
unbounded queue still has to be supplied from outside.

## What the five-rule queue can do

**Five-rule Bobbin can evaluate [arbitrary NAND circuits with shared
gates](../research/bobbin/logic_return/Processor.md)** from explicit binary
queues of polynomial length. True empties the queue. False reaches
a cycle that never empties. Predicting emptiness at a unary command
time is P-complete. This result concerns the cyclic tag system.
Its transfer to ordinary Rule 30 at polynomial cost is open.

[A two-symbol Turing tape](../Rule30/BobbinLogicReturnCyclerTwinHalt.lean)
now runs on this five-rule source up to **any chosen step limit**.
One set of control words works across all finite input tapes.
After 244n + 91 whole sweeps, the third queue bit says whether the
machine halted by step n. The control words depend on the limit.
This sample needs an observer that tracks the source sweeps. We
still need an unbounded controller and a local Rule 30 alarm.

The **five-rule Bobbin program** can also [simulate a cyclic-tag
queue](../research/bobbin/logic_return/Rack.md) for **any prescribed
finite number of updates**. In 32 sweeps it consumes a bit, retains
the rest of the queue and appends the selected data. Later updates
read the generated bits. The five-rule program still needs enough
control material for the requested number of updates. A
[self-reproducing sequence](../research/bobbin/logic_return/Mirror.md)
grows a list of addresses, but each pass needs the right incoming
phase. This is an abstract queue result. Autonomous renewal and a
general physical halt signal remain open.

Two further experiments test how a result can control later work.
On the [eight-rule board](../research/track/spool/spindle_axle_dial_meter_cycle.md),
zero tests feed one another and a two-bit register returns every 192
ticks while a pulse is pending. On the [abstract five-rule machine](../research/bobbin/logic_return/Resonance.md),
two stored counts can select one of four programs, using two residues
modulo five per test. A [52-sweep rewrite](../Rule30/BobbinLogicReturnSubstRampStep.lean)
also selects between two transformations of an arbitrary binary word.

The five-rule queue can also [rebuild a small controller from its own data](../research/bobbin/logic_return/Resonance.md).
With 5n or 5n+1 high input bits, it picks a continuation and leaves
n or n+1 units. On the eight-rule side a [generated delay](../research/track/spool/spindle_axle_dial_meter_beat.md)
drives repeated two-bit arithmetic. These are separate results. Neither
yet supplies all the feedback needed for a universal machine.

The [five-rule source](../research/bobbin/logic_return/Uniform.md) can
now read a count one base-25 digit at a time. At each stage a single
queue bit can express any chosen test on the digits read so far. The
compiler needs the number of stages up front. A [different version](../research/bobbin/logic_return/Boundary.md)
can divide repeatedly with an extra operation at the rear of the
queue. Connecting that operation to live head data is still open.

A [five-sweep gate](../research/bobbin/logic_return/CyclerTwinPulseReload.md) uses the previous result to select another count. A [fixed 210-bit word](../research/bobbin/logic_return/CyclerTwinPulseAlarm.md) in the consumed queue bits detects exhaustion for two terminal programs. The [program size bound](../research/bobbin/logic_return/CyclerTwinPulseCapacity.md) leaves open how to renew the program. The detector belongs to the source queue.

## Other routes to universality

* The [five-rule source](../research/bobbin/logic_return/Switch.md)
  can apply any finite list of Boolean gates and empty its queue
  exactly on a true result. A separate Rule 30 compiler for the
  same list produces a stationary alarm with that verdict. Both
  compilers take the instructions in advance.
* A [five-rule stack operation](../research/bobbin/logic_return/Base25.md)
  consumes a bit and selects the next program in 45 sweeps. Its
  unary encoding uses powers of 25. The controller still needs
  a way to regenerate its own instructions indefinitely.
* The [five-rule Bobbin compiler](../Rule30/BobbinLogicReturnCallsTag.lean#L78)
  handles **any cyclic-tag program up to a chosen step limit**.
  Each instruction takes twelve source sweeps. The compiler uses the
  input length and limit without reading the input bits. Removing the
  limit requires [renewing the control words](../Rule30/BobbinLogicReturnCallsDriver.lean).
  A [search for a reusable controller](../research/bobbin/logic_return/Fold.md)
  now reduces one proposed construction to a test of a single finite
  word. Finding a passing word for a universal program and realizing
  the construction physically are both open.
* A [Rule 30 counter with a stored bit](../research/bobbin/relay/GROWTH.md)
  supports [36 update tables](../Rule30/BobbinRelayRailFifteenBranchPickFlipTable.lean).
  One bit controls the next bit and a signed unit change. A separate
  [zero test](../Rule30/BobbinRelayRailFifteenBranchPickFlipReset.lean)
  can control a fresh count, but clears the previous one. Reporting
  the value uses scheduled observations.
* [Meter](../Rule30/LampStopOctaveMeterSelect.lean#L81) has a fixed
  536-cell detector. A request selects a starting count and a finite
  command list changes it. The detector fires exactly for a positive
  final value. Without a request it stays silent forever.

## How far can two counters run?

Other boards isolate specific parts of the two-counter simulation.

* [Octave](../research/general/lamp_stop/OCTAVE.md) reads the starting
  counters in binary and reports whether **any three consecutive
  instructions** reach a stop. It retains the branch decisions needed
  for this test. The two full updated numbers still need to be preserved.
* A [two-division board](../research/track/spool/quotient.md) passes a
  generated high to the next output and the stationary detector. Erasing
  that cell in a diagnostic run changes both. The board covers a specific
  pair of decrement instructions.
* A [scripted counter](../research/bobbin/relay/FIFTEEN.md) executes
  increment, hold and guarded decrement on one schedule, preserving
  every unread order. Its count has no fixed limit. The zero test is
  visible at a moving site and the orders are installed in advance.

The [Twin board](../research/track/spool/twins.md) exposes the full queues. One Rule 30 run displays the full tapes after two
consecutive counter instructions. A stationary alarm tests the second
destination using its own copy of the input. It can fire before the
first tape display returns. A generated bit on the display side
[controls the second moving decision](../Rule30/TrackSpoolDuoPathWitness.lean).
We still need a repeatable transfer from the updated tape to both
the next instruction and the detector.

Separate memory experiments [fetch a bit and its instruction at a
computed address](../research/general/grid_revisit/INDIRECT.md) and
[reuse generated operands](../research/general/ring_scan/RELEASE.md).
[Replay two linked gates](../research/general/ring_scan/LINK.md) to see
how a single stored bit changes the next result.

## What the reader has to do

[One continuously moving probe](../research/queue_dial/chase/README.md)
can read the head of a compiled cyclic tag queue on one uninterrupted
Rule 30 orbit. It reads at most two adjacent cells per tick and moves
one cell east or west. For the fixed five-rule source, two external
widths become equal exactly when the encoded two-counter program
halts. The observer schedules each read, updates the widths, and
checks equality. Replacing those operations with a signal generated
by the cells remains open.

A [different observer](../research/queue_dial/fresh/README.md)
uses a growing line of comparison sites. Each has 13 possible pulse
counts. At command entry the current site reports zero, one or empty.
It then passes the reader to the first disagreement, where one or
three pulses suffice to finish the deletion. A rear width still times
loading and appending. The [fixed receiver](../research/queue_dial/tint/README.md)
offers a useful caution. Its entire relay stream is identical for
two raw inputs to the same five-rule program, one halting and one
nonhalting. The selected observation times carry essential information.

A [separate reader](../Rule30/TrackPairReadSnapshotTheorem.lean#L69)
checks a proposed history using the width of one row. A
[control using Rule 60](../research/general/rule60_control/README.md)
shows why the reader’s work matters.

A smaller eight-rule program with payload `0101` has a
[recurring physical alarm](../research/general/lamp_stop/SHUTTLE.md)
on a mixed-input family. Lean now [decides its halting problem](../research/track/spool/settle.md)
for every Weave input at phase 0 or 4. That rules out a universal
halting reduction to these starts. The [199-ray bridge](../research/general/lamp_stop/CARRIER29_RIM_DUET_BRIDGE.md)
now uses a zero decision to start the next count. The
[research priorities](../research/project/handoff/december25.md) focus on
reusing a stored result to control later memory operations.

[Compare the constructions](universality.md#where-does-the-computation-happen) ·
[Examine the reader](https://rule30.computer/#simulator?computer=eight&study=current-row) ·
[Check the limits on short signals](../research/track/snapshot_cook/README.md)
