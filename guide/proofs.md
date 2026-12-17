# Lean proof index

[Reading guide](../README.md#reading-guide) · [Results by approach](https://rule30.computer/#proof) · [Run the simulator](https://rule30.computer/)

## What is proved

The [theorem audit](../tests/Audit.lean) lists the results checked by
`make proofs`. See [Build and run locally](build.md) for the toolchain.
The table below is a selection organized by Lean module.

Rows are functions from the integers to bits. The local update is
`left XOR (center OR right)`. Every result below concerns the infinite line.

| Lean module | Theorems and scope |
| --- | --- |
| [Queue clocks](../Rule30/CompassAxleAlarm.lean), [continuous test](../Rule30/ForwardWitness.lean) and [Bell timing](../Rule30/ForwardBell.lean) | These readers work for every program and input on the respective encodings. They use unbounded positions outside Rule 30. |
| [Bell gate](../Rule30/CompassBellGate.lean), [orbit](../Rule30/CompassBellOrbit.lean) and [output](../Rule30/CompassBellOutput.lean) | Every table and input. At a recognized launch one tick computes the marked event. The output row encodes the program, phase and tape. |
| [Stop flag](../Rule30/CompassSirenGate.lean) and [persistence](../Rule30/CompassSirenGrow.lean) | A first marked one writes 0110. A pair of ones persists on all later logical queues. One physical tap reports a flag at qualified reads. |
| [Simultaneous Queue reader](../Rule30/ForwardBounce.lean) and [three Bell heads](../Rule30/CompassBellHeadsVisit.lean) | The Queue reader uses only the current row but retains positions. Bell's one-cell readers can be far apart in time. |
| [One-cell detector](../Rule30/QuickLibrarySteerHeard.lean) and [counting choices](../Rule30/QuickLibraryPace.lean) | A steering return is detected by three samples of one cell. A separate threshold scan reports at ten fixed sites. |
| [Single row](../Rule30/CompassSealAlarm.lean) and [order](../Rule30/CompassSealOrder.lean) | Two absolute edges and one raw bit give an exact marked event when a reader checks the candidate history. |
| [Control experiment](../Rule30/CompassSealControl.lean) | The same reader returns identical answers at every tick on a solid interval expanding over a fixed stripe. |
| [Bell cursors](../Rule30/CompassBellDuetVisit.lean) and [Queue cursors](../Rule30/ForwardDuetRead.lean) | Two observers moving forward through the same history suffice. They may read rows arbitrarily far apart in time. |
| [Stationary alarm](../Rule30/CompassQueueMaskCode.lean) | For the one-rule program appending 011, an alarm at sites 0 and 1 detects eventual emptiness for any input. The capture time is set in advance. |
| [Finite-memory test](../Rule30/CookMonitorSearch.lean) and [applications](../Rule30/CookMonitorQueue.lean) | Eventual acceptance by any fixed computable finite controller that sees each moving row is decidable on the installed layouts, at fixed program on Queue. |
| [Stationary Queue](../Rule30/CompassQueueStation.lean) | A prescribed generated read controls a permanent alarm on a one-rule family with one variable bit. |
| [Three-entry decision](../Rule30/CompassTriadSource.lean), [pass bound](../Rule30/CompassTrimBound.lean) and [classification](../Rule30/CompassClassTest.lean) | Marked reachability is decidable for every three-entry table. A test on the two unmarked entries decides regularity. |
| [Active word](../Rule30/WatchHeadBeaconGrowth.lean) | Every bit can affect whether an externally read queue drains or grows without bound. |
| [Queue steps](../Rule30/CompassQueueState.lean), [empty tape](../Rule30/CompassQueueTrial.lean) and [marked one](../Rule30/CompassQueueMarked.lean) | Every cyclic tag table and tape. An external observer selects the steps on one trajectory. |
| [Ring signals](../Rule30/CompassRingSignal.lean) and [three cells](../Rule30/CompassRingTriple.lean) | At a recognized start, read the phase and the head or detect emptiness. |
| [Cursor](../Rule30/CompassShuttleTrial.lean), [memory bound](../Rule30/CompassShuttleMemory.lean) and [sensor](../Rule30/CompassBeamTrial.lean) | Alternate ways to find the end of a Ring command. The sensor positions encode information from earlier rows. |
| [Free words](../Rule30/Cook.lean), [finite search](../Rule30/CookSearch.lean) and [recurrence](../Rule30/CookQueue.lean) | At fixed program, every input gives the same spatial and temporal words on both layouts. The conditional reduction still applies to other encodings. |
| [Walk](../Rule30/WatchHeadWalkDecode.lean), [allocation](../Rule30/WatchHeadSlotsCycle.lean) and [release](../Rule30/WatchHeadRefundReuse.lean) | Every pair of amounts occurs repeatedly. In separate circuits the first free slot chooses the delay and a freed record stops a later scan. |
| [Width choice](../Rule30/TideChoice.lean) and [recurring gate](../Rule30/TideNor.lean) | Two distant bits choose one of three changes in width. A growing word repeatedly shortens. |
| [14-tick gate](../Rule30/PortWriteGateRun.lean), [distant input](../Rule30/PortWriteGateWitness.lean) and [snapshot](../Rule30/PortWriteGateRead.lean) | The answer returns as an operand on every visit. A framed input can be recovered from a single later register. A change at site 257 changes answer 95. |
| [Recurring equality](../Rule30/WatchHeadEquityRepeat.lean) | Equality controls which value grows. Both changed values return to the test. After the first equality their difference is bounded. |
| [Two-word scan](../Rule30/CompassSweepEncoding.lean) and [ternary loop](../Rule30/CompassTritProgram.lean) | A retained digit becomes an operand in a later scan. Division and arbitrarily long sequences of decrement and reload occur. |
| [Common futures](../Rule30/CompassTritMerge.lean) and [fixed observation](../Rule30/CompassTritMoving.lean) | Initial ranks eventually merge. For each fixed computable predicate of the moving row on one board, eventual acceptance is decidable. |
| [Overlapping registers](../Rule30/TransitPanelMemory.lean) | One triple passes a computed bit to the next. The observation schedule can be prepared independently of the lower data. |
| [Repeating comparison](../Rule30/WatchHeadRenewReturn.lean) and [decoder](../Rule30/WatchHeadRenewDecode.lean) | Every eight ticks one balance increases. The comparison writes to a separate pair and repeats at larger amounts with the same difference. |
| [Two linked tests](../Rule30/WatchHeadCascadeRun.lean) | Test equality, change one of two new amounts, test the updated pair and direct another write. |
| [Nested count](../Rule30/CompassTallyLevels.lean) and [Gray-code updates](../Rule30/CompassGrayEncoding.lean) | Two interleaved words keep all unselected bits. Each new bit controls a later write in the other word. |
| [Signed count](../Rule30/Quad/GliderTallyProgram.lean) | A timing difference stores an integer. A zero test on nonnegative values selects a physical write. |
| [Read after reset](../Rule30/QuickLibraryPulseDeckRead.lean) and [fixed detector](../Rule30/QuickLibraryPulseDeckReach.lean) | Recover both members of a pair and select a bit at arbitrary depth on an incoming tape. |
| [Three returning bits](../Rule30/ForwardBalance.lean) | The program bit and both data bits return on each visit to a station. |
| [Moving receiver](../Rule30/RayListenPhase.lean) and [exchanges](../Rule30/RayListenTape.lean) | A shared external decoder works at every width of at least two. Physical exchanges recur with exactly fifteen possible instruction pairs at sufficiently high levels. |
| [One-way scan](../Rule30/TransitSweepScript.lean) and [borrow](../Rule30/TransitPostBinary.lean) | Any finite sequence of unary functions. In another layout an incoming bit controls subtraction modulo a power of two. |
| [Unit transfer](../Rule30/WatchHeadSplitWalk.lean) | Balances exchange roles at zero and a lap counter grows. Their sum stays fixed. |
| [Conditional increment](../Rule30/CompassPulseCycle.lean) and [next read](../Rule30/CompassPulseHandoff.lean) | Test any finite word and reuse a changed digit on the next visit. The test word stays constant. |
| [Growing bank](../Rule30/ForwardWall.lean) | Each controller uses its earlier results. Every sweep adds another controller. |
| [Write and reset](../Rule30/MotorLoopCausal.lean) and [three inputs](../Rule30/MotorTriple.lean) | A new bit controls a later reset. Three independent operands can be recovered after a controlled flip. |
| [Subtraction and zero flag](../Rule30/ForwardBorrow.lean) | The first word's zero flag selects whether to decrement the second. Both widths are arbitrary. Readings are serial and recur unchanged. |
| [Data-dependent turn](../Rule30/QuickLibrarySteerEncode.lean) | A growing word directs a traveling reader. A difference between two fixed sites occurs exactly on the returning branch. |
| [Watched deadline](../Rule30/WatchBound.lean) and [decision procedure](../Rule30/WatchDecide.lean) | With the specified period-seven left half and any right half, the first `01` at sites 0 and 1 is before 4 × 123⁸⁷ ticks or never occurs. |
| [Four-bit compiler](../Rule30/CompassFourProgram.lean) and [converse](../Rule30/CompassFourComplete.lean) | Exactly 32,768 operations in the four-ray layout with two spacers. |
| [Counter](../Rule30/CompassFourRead.lean) and [fixed test](../Rule30/CompassFourAlarm.lean) | Reconstruct the register at arbitrary precision. With a period-seven left tail, test positivity of the initial count. |
| [Zero tests](../Rule30/WatchHeadChain.lean) and [carries](../Rule30/WatchHeadCarry.lean) | A finite chain preserves unread fields. A separate carry scan reuses a written value at every digit. |
| [Two outputs](../Rule30/Dual.lean) and [expanding array](../Rule30/ForwardArray.lean) | Write both bits in a finite program. On another layout every old register runs again alongside a fresh register. |
| [Spacers](../Rule30/TransitPinFour.lean) and [minimum time](../Rule30/TransitReturnMinimum.lean) | Minimum span for full four-bit triangular logic and a sharp 64-tick worst case for a smaller library on adjacent bits. |
| [Shuttle join](../Rule30/Quad/ShuttleCommon.lean) and [growing history](../Rule30/Quad/FunnelMemory.lean) | A common gate after a choice of sources. An independent 368-tick loop preserves recoverable old words. |
| [Front](../Rule30/Front.lean) | A rightmost difference moves right one site per tick. A localized glider recurring against the same shifted background has that speed. Exact injective block simulation of an erasing automaton is impossible. |
| [Locality](../Rule30/Locality.lean) | The light cone gives a linear delay lower bound when a head change must modify a distant end marker in a literal queue. Fixed-time updates with fixed displacement fail under these assumptions. |
| [Cascade](../Rule30/Cascade.lean) | In coordinates `y(j,t) = x(offset+t-j,t)`, each cell toggles when either predecessor is high. For a periodic right tail of period q, any event on the first n cells in this frame occurs, if ever, before tick 2^(q+n). A blank right tail improves the bound to 2^n. A stationary observer falls outside this argument. |
| [Simulation](../Rule30/Simulation.lean) | A cyclic tag system pops its head, appends the current rule on a 1, then advances the phase. Empty tapes halt. A simulation relation with initialization, positive durations, no early alarms and eventual halt signaling implies both directions of halting equivalence. |
| [Pinned](../Rule30/Plan/Pinned.lean) | A site permanently equal to 1 fixes its next two neighbors within nine ticks. Any fixed detector on an alternating left background has a computable search bound. |
| [ShortAlarm](../Rule30/Plan/ShortAlarm.lean) and [Probe](../Rule30/Plan/Probe.lean) | A verified executable test for eventual `0`, `1` or `11` on any finite patch between periodic tails. |
| [Recurrence](../Rule30/Plan/Recurrence.lean) | On any infinite row, `11` returns arbitrarily late at every fixed pair of sites iff the left side has no alternating tail and the orbit never becomes globally zero. This includes every nonempty finite seed on a blank background. |
| [Quiet](../Rule30/Plan/Quiet.lean) | All eight detector tests are silent forever. Coverage of every pattern excludes every instantaneous predicate of that window. With alternating left tails, common-prefix encodings can give identical infinite traces on opposite pilot outcomes. |
| [Header](../Rule30/Plan/Header.lean) | No fixed predicate of the five header cells detects the pilot's mark for this family of encoders. [The finite proof](../Rule30/Plan/PackedCheck.lean) uses kernel reduction. |
| [Pass](../Rule30/Plan/Pass.lean) and [Windows](../Rule30/Plan/Windows.lean) | A complete scan with padding preserves marked-instruction reachability. Local window closure, initialization and decoding suffice for the proposed simulation. The concrete invariant is open. |
| [TwoBitPilot](../Rule30/Plan/TwoBitPilot.lean) | Six inputs rule out any individual two-bit block lookup table for the pilot under either proposed clock, even with arbitrary fixed shared exteriors. |
| [Boundary](../Rule30/Plan/Boundary.lean) | Two finite temporal traces suffice to replace any right exterior on the required output window. Lean verifies how to generate every trace class and force a new left bit. |
| [Growth](../Rule30/Plan/Growth.lean) | A three-instruction source program doubles its logical tape each pass while preserving all input information. A Rule 30 implementation remains open. |
| [Wire](../Rule30/Wire.lean), [WireTiles](../Rule30/WireTiles.lean) and [WireEncoding](../Rule30/WireEncoding.lean) | A ternary shift, exact continuous detectors, message initialization, preservation of the entire tape, and a time bound for every fixed detector on this channel. |
| [Two memory banks](../Rule30/TwoBanksRead.lean) and [computed addresses](../Rule30/AddressRead.lean) | Exactly one cell per bank changes. A later read depends on the selected cell. Changing the last X write redirects the next Y write. |
| [Routed pairs](../Rule30/Crossing/BankPass.lean) and [long links](../Rule30/Crossing/BankCarry.lean) | Any finite sequence of independent preloads on common periodic tails. A single changed output can affect all subsequent pairs. |
| [Delayed write](../Rule30/RecurrentFlow.lean) and [NOR routing](../Rule30/NorDestination.lean) | Recurring transfer between registers and selection of a destination by a computed gate on a separate single-cell seed. |
| [Computed index](../Rule30/CollisionDot.lean) and [first match](../Rule30/CollisionMemory.lean) | An input-dependent address routes the selected bit to a stationary gate. |
| [Stationary alarm](../Rule30/TritProgram.lean) | Exact set of alarm times for every three-state binary automaton, including silence throughout a rejected run. |
| [Two-register programs](../Rule30/Coupled.lean) and [sequencer](../Rule30/Sequencer.lean) | Conditional arithmetic, a physical carry and a separate eight-cell program visiting every four-bit state. |
| [Deep registers](../Rule30/TappedCPU.lean) and [copies](../Rule30/ArchiveMemory.lean) | A conditional operation at every depth of the counter. On another orbit, arbitrarily many copies simultaneously retain a finite word. |
| [NAND commands](../Rule30/NandRewrite.lean) and [loading](../Rule30/NandLoad.lean) | Readback after any finite sequence of diagnostic rewrites, with arbitrary waits between passes. |
| [Two writes](../Rule30/RulerReturn.lean) and [arithmetic control](../Rule30/ArithmeticRuler.lean) | A physical gate at every digit and a recurring control supplied by a polynomial zero test. |
| [Signed memory](../Rule30/PhaseMemory.lean) and [continuation](../Rule30/PhaseBranch.lean) | Exact integer increments and a common arrival time for a gate testing nonnegative sums. |
| [Parallel banks](../Rule30/Crossing/Parallel.lean) | Independent pairs on a finite array and repeated reads after a simultaneous diagnostic change. |
| [Seven-state compiler](../Rule30/SevenFormula.lean) | Formula-dependent initialization using constants, input bits and their complements. Answers recur indefinitely. |
| [Action schedule](../Rule30/ActionTiming.lean) | A raw four-cell strip realizes all 8,192 allowed maps within 65,536 ticks. |
| [Clock](../Rule30/Clock.lean) and [Counter](../Rule30/Counter.lean) | A finite search for a permanent flip at each power-of-two delay and a counter showing every n-bit word exactly once per cycle. |
| [Fanout](../Rule30/Fanout.lean) and [RightDecode](../Rule30/RightDecode.lean) | Finite seeds with append-compatible prefixes, two independently decodable copies at every time, and periodic simultaneous restoration. |
| [Commands](../Rule30/Commands.lean) | A compiler for any finite sequence of pairs of control bits, with one-bit folds and a fixed periodic exterior. |
| [Register](../Rule30/Register.lean) and [Nand](../Rule30/Nand.lean) | All 16 Boolean gates, composable register instructions, arbitrary finite NAND folds and final carrier readout. |
| [Print](../Rule30/Print.lean) and [RegisterPower](../Rule30/RegisterPower.lean) | The 56-bit physical transcript, 28 distinct final-state effects, counting modulo four and the unary modulo-three exclusion. |
| [Loop](../Rule30/Loop.lean) | A conditional load, indefinitely repeated one-bit feedback, and the effect of overwriting its physical write or read. |
| [MovingCounter](../Rule30/MovingCounter.lean) | Eight reversible two-bit effects, a visible half-adder and a repeated encoded Toffoli with three independent inputs. |
| [Packet](../Rule30/Packet.lean), [tables](../Rule30/PacketTables.lean) and [programs](../Rule30/PacketPrograms.lean) | Every three-state automaton, a tight five-command compiler and a perpetual counter modulo three. |
| [Weighted](../Rule30/Weighted.lean) and [Displacement](../Rule30/Displacement.lean) | State-dependent duration, signed accumulation and a decoder recovering both the count and the register. |
| [Balance](../Rule30/Balance.lean) and [Square](../Rule30/Square.lean) | Equal counts with two probes or one fixed site, at scheduled ticks. |
| [OtherAlarm](../Rule30/Plan/OtherAlarm.lean), [BlockAction](../Rule30/BlockAction.lean) and [QueuePeriod](../Rule30/QueuePeriod.lean) | Sliding pair alarms, constraints on exact parallel block updates and the exact periods of ideal NAND queues. |
| [Routing](../Rule30/Routing.lean), [power](../Rule30/RoutingPower.lean) and [load](../Rule30/RoutingLoad.lean) | Three raw inputs, every program prefix and the exact set of 192 permutations. |
| [Pulses](../Rule30/Pulse.lean), [register](../Rule30/PulseRegister.lean) and [chain](../Rule30/PulseChain.lean) | Arbitrary-width toggle gates, readout by the instruction set and composition along a finite chain. |
| [Lookup](../Rule30/Lookup.lean) | All 65,536 truth tables with recurring physical output. |
| [Crossing](../Rule30/Crossing) | Conditional updates, delayed reads, a computed selector and a growing scan. |
| [Diagonal](../Rule30/Diagonal.lean) and [Sections](../Rule30/Sections.lean) | A transducer encoding and separation of distinct histories on a common suffix. |
| [Zero return](../Rule30/ZeroReturn.lean) and [growing gate](../Rule30/GrowingGate.lean) | A permutation on circular words, a doubling rule and a concrete growing clock. |
| [Ruler](../Rule30/Ruler.lean), [carries](../Rule30/RulerCarry.lean), [program](../Rule30/RulerProgram.lean) and [exit](../Rule30/RulerExit.lean) | A single defect supplies infinitely many recurring digits with causal carries. A programmed variant repeats a finite packet program. |
| [Programmable](../Rule30/Programmable.lean) | A 48-cell layout with 512 programs, a proof of restoration and a sharp four-round bound. |
| [Formula compiler](../Rule30/FiveFormula.lean), [physical steps](../Rule30/FivePulse.lean) and [composition](../Rule30/FiveRun.lean) | Each seed site is a constant or a literal input copy. A raw cell reports the value of any finite Boolean formula. |
| [Forward](../Rule30/Forward.lean), [parallel array](../Rule30/ClockTiles.lean) and [NAND link](../Rule30/NandLink.lean) | Multiplexing with a two-tick return, parallel gates and an adjustable delay. |
| [Selectors](../Rule30/Crossing/Infinite.lean) and [periodicity](../Rule30/Crossing/Tail.lean) | An indefinitely reusable read with data-dependent timing. |
| [Toffoli countdown](../Rule30/ToffoliCountdown.lean) and [counter program](../Rule30/CounterProgram.lean) | Register updates during a countdown and a control bit that adds to or subtracts from another operand. |
| [Branch](../Rule30/Branch.lean), [handoff](../Rule30/BranchRail.lean), [finite driver](../Rule30/FiniteDriver.lean) and [loop](../Rule30/BranchLoop.lean) | A sequence of conditional tests with both a finite continuation and a repeating version on periodic tails. |
| [Polynomial](../Rule30/Polynomial.lean) and [Diophantine](../Rule30/Diophantine.lean) | A polynomial compiler, a single-site zero test, and an explicit reduction conditional on a Diophantine representation. |
| [Arithmetic](../Rule30/Arithmetic.lean), [Odometer](../Rule30/Odometer.lean) and [Accumulator](../Rule30/Accumulator.lean) | Adding a countdown to an arbitrary-precision register and a limit on fixed-width serial arithmetic. |
| [Countdown](../Rule30/Countdown.lean), [Preload](../Rule30/Preload.lean) and [ZeroTest](../Rule30/ZeroTest.lean) | A destructive zero test, an arbitrary continuation on the same orbit and a unary countdown. |
| [PhaseGate](../Rule30/PhaseGate.lean) | A clock marker and a terminal physical NAND of count parity and a trit predicate. |
| [Channel](../Rule30/Channel.lean) and [PeriodicChannel](../Rule30/PeriodicChannel.lean) | Composition with changing register widths, including indefinite execution on a periodic stream. |
| [PhaseLatch](../Rule30/PhaseLatch.lean) and [ClockLoop](../Rule30/ClockLoop.lean) | Parity-dependent delay, trit transfer, self-timed repeating control and single-site interventions. |
| [ClockFour](../Rule30/ClockFour.lean) | Physical equality modulo four, conditional write and permanent storage after a single-site switch. |
| [Wake](../Rule30/Wake.lean) | Five bits of rolling memory, 16 simultaneous gates, two causal links and an externally recoverable history. |
| [Edges](../Rule30/Edges.lean) | A finite search bound for any finite-memory observer of both outward-moving half-lines on periodic tails. |
| [FixedQueue](../Rule30/FixedQueue.lean) | Fixed-site NAND queue samples, controlled flips and failures beyond the fitted horizon for queue lengths 2, 3 and 4. Length 4 uses an XOR reader. |
| [Toffoli](../Rule30/Toffoli.lean) | Two ticks apply controlled-controlled-NOT to three data bits and preserve both controls. |
| [Carrier](../Rule30/Carrier.lean) | A left-moving bit, two independent inputs, and an AND and persistent NAND gate. Run `python3 -m research carrier` to rediscover the background. |
| [Reader](../Rule30/Reader.lean) | A finite seed realizes any prescribed finite vertical trace. Coding each input bit as `b0` and ending with `11` gives a verified deletion-only reader. |
| [Stream](../Rule30/Stream.lean) | Any n prescribed bits followed by ones forever can be compiled into a patch of 4n+1 cells with a fixed alternating left tail and a blank right tail. |
| [Latch](../Rule30/Latch.lean) and [Tag](../Rule30/Tag.lean) | `Latch.observe` verifies every sampled head and the exact halt tick, including silence between clock ticks. `Latch.correct` proves halting equivalence for any single nonempty all-ones appendant. |

## The latch construction

For an input word, prescribe the site-zero stream by replacing each bit
`b` by `0bb0`, then adding a single `0` and an infinite run of `1`s.
The encoder does this without executing the tag program. It first evolves
the right half from a blank background under the specified boundary bits.
It then reconstructs the left half backwards from a stationary checkerboard,
using left permutivity. The actual simulation runs autonomously.

* At the beginning of each packet, either the right half is blank or site
  one is high. A zero packet preserves this state. A one packet sets site
  one high at the next boundary and preserves a previously set latch,
  regardless of the remaining cells on the right.
* At source step j, test for `01100` at sites −3 through 1 at tick 4j.
  This means that site one is low and the next four site-zero samples
  starting now are `0111`. If active, read the head at site zero at tick 4j+1.
* The latch records whether any 1 has caused an append. After all input
  bits are consumed, any nonempty remainder consists entirely of ones
  and stays nonempty. Otherwise the detector fires.

All positive appendant lengths have the same head and halting behavior.
The latch discards multiplicity, so the full growing tape cannot be decoded.
This construction computes a simple property of the original input. It
does not supply arbitrary queue storage.

## Other work

With a single black cell on an otherwise blank line, could that cell
eventually repeat forever? [The center column notes](../research/general/center/README.md) give
necessary conditions for any proposed period and kernel-checked exclusions
for 50 particular repeating words, including all their rotations. The [latest bounds](../research/general/high_notes/README.md) require
at least `k+3` zeros for every period of length at least `24 × 3^k`.
For either symbol, fixing an upper limit on how often it appears also
bounds the period length. Eventual alternation and the general question
remain open here.
