# A proof plan for Rule 30 universality

**Open question.** Can one Rule 30 encoding of a universal program
give different physical executions on different inputs, with internal
feedback, unbounded rewritable storage and a fixed halt detector?
The [comparison](../../../guide/universality.md) separates these four
requirements. A simulation should identify the physical word after
a source step and show how it supplies the next step indefinitely.

**Earlier reduction.** The reader performs essential computation. The
[Lean theorem](../../../Rule30/TrackPairReadSnapshotTheorem.lean#L69) reduces two-counter
halting to eventual acceptance on finite Rule 30 rows. The external test
derives a proposed history from the current width, checks the eight-rule
table and reads one zero interval. Halts are detected arbitrarily late.
The result is Σ₁⁰-completeness for this particular observation.

**Limits of the earlier encoding.** A local signal alone would still leave
open how the physical queue advances.
On [the original orbit](../../../Rule30/TrackPairReadSnapshotOrbit.lean) every
freely translated finite collision replays across inputs. On the
[width encoding](../../../Rule30/TrackSnapshotCookCM.lean), both of Cook’s own
signals occur on divergent inputs. A bounded right-edge window also
[has decidable reachability](../../../Rule30/TrackSnapshotLimitTable.lean) even
with width metadata. These bounds leave other encodings and absolute
sites available.

First, look for a self-sustaining physical execution of the eight-rule
source. The [three streamed generations](../../track/ribbon/README.md)
supply a concrete test of whether the next operation actually uses
generated records. Second, study the five-rule machine's source power
and how fresh writes could steer the [stationary controller](../../bobbin/lanes/README.md).
Third, extend the physical two-counter transfers. The
[literal work tape](../../general/grid_delay/TAPE.md) has local conditional
writes. The [growing clock](../../penta_toll_swift/bell/README.md) can
trigger a fixed observer on a literal Boolean condition. The challenge
is making a test on stored data control a later operation. The [Universality page](https://rule30.computer/#proof)
links the six approaches and their checked results.

**Immediate target.** Use a generated command to decide when the
receiver should listen again. Make this work after arbitrarily many
failed attempts on the same orbit. A first mark must still reach a
fixed window, with no report at any time on every unmarked input.

The [partial alarm](../../flare/partial/README.md) already rules out false reports
for every cyclic tag program. It misses halts after a write whose
length is not a multiple of the phase count. [Octave](../../compass_bell_seven_sound/rivet_octave/README.md)
lets every generated data bit influence a stationary detector with
a scheduled last test. [Holly](../../hidden_tile/holly_sixteen_tag/README.md)
rewrites a small tape and keeps testing it without a last appointment.
The next construction needs both properties for unbounded data.

**Simulation.** A [four-site Rule 110 ring](../../double_relay/reel_four/README.md)
regenerates indefinitely. A [capacity bound](../../general/simulation110_capacity/README.md)
limits any attempt to keep its timing and clean packet format at larger
widths. Try retaining history or restricting the source to the rows
needed in Cook's construction. A successful simulation must also
translate halting into a physical event.

**Most promising combinations for cyclic tag halting**

1. Send a genuine marked head through a protected path to a fixed
   alarm. [Lens](../../forward_loom/lens/README.md) does this on two families of
   sparse-tag inputs that have no regular separator. Its receiver
   still has a length-dependent appointment. [Sluice](../../watch_head_canal/sluice/README.md)
   brings many possible marked launches to a common receiver. The
   prefix determines where the installer places the contact.
   [Tide](../../watch_head_canal/tide/README.md) allows varying numbers of complete
   generations at the same length. [Square](../../watch_head_canal/square/README.md)
   separates a generated mark after arbitrarily many halving
   passes from high decoys that no fixed finite-state scanner of
   the raw input can distinguish. The installation prepares one
   contact from the length and loads later comparisons. Replace
   those comparisons with tests driven by the live tape.
   [Spruce](../../hidden_tile/spruce/README.md)
   takes a step toward feedback. A generated bit sets the raw input
   of a second Queue on the same orbit. The second generated head
   [gives a stationary alarm](../../hidden_tile/spruce_alarm/README.md) directly.
   [Cedar](../../hidden_tile/cedar/README.md) returns a generated result to a fresh
   singleton on the same reader forever. Its window moves west and
   its data amount to one bit. Connect that kind of recurrence to
   unbounded changing tape and a stationary detector.
   [Twig](../../hidden_tile/twig/README.md) now returns two live bits to new
   writers. A fixed oscillator receives the result at a preinstalled
   ending. [Ivy](../../hidden_tile/ivy/README.md) returns both data bits to
   fixed sites indefinitely. This still needs access to an
   unbounded sequence of changing symbols.
   [Sieve](../../forward_loom/sieve/README.md) rejects even an identical parsed
   payload at a false date after multiple generated passes. It
   requires a separately installed comparison.
   [Offset](../../watch_head_canal/offset/README.md) gives exponentially many
   dates at one length for a single positive source command.
2. Keep testing after a miss. [Islands](../../quick/islands/README.md) lets
   earlier writes decide which generated heads report. One live bit
   selects all later tests. It gives the exact list of marks on
   every tape of one four-entry program. [Site 1](../../quick/islands_signal/README.md)
   even distinguishes failed tests from gaps. The number of active
   opportunities is still bounded by the input length. A
   [ten-phase comparator](../../quick/islands_grove/README.md) now performs tests
   after arbitrarily many rewrite generations. Its trial slots are
   determined by lengths and depth. Make a new
   opportunity from the generated tape itself.
3. Turn the terminal singleton of [Drain](../../general/drain/README.md) into an exclusive
   event. A [one-bit memory](../../compass_queue/flare_column/README.md) can
   detect a selected head of any table at site 2. Replace the
   selected opening with a channel that ordinary execution keeps
   blocked for as long as it continues. A [period-11 oscillator](../../compass_queue/flare_heartbeat/README.md)
   already runs through arbitrary waits in a Flare receiver. A report
   kills an expected high bit. Send the true final symbol to this
   oscillator without computing a contact time during installation.
   [Cable](../../watch_head_canal/cable/README.md) now isolates a physical sender
   from the receiver until release. [Blink](../../forward_loom/blink/README.md)
   gives the falling transition of a marked head at a legal launch.
   It still needs an external choice of launch coordinates.
4. Use [Bell](../../compass_bell/overview/README.md) in parallel. Seek a physical test
   for a real command opening that rejects every intervening pulse.
   A longer freely placed pattern on the same moving clock fails
   even for [whole movies](../../general/cook/README.md). The [Ping test](../../tempo/field_carry_ping/README.md)
   uses four fixed samples of one column to recognize the first in
   a run of marks on Chime. This tests a restricted program using a
   real returning bit. The next challenge is to expose the right
   contacts on an unbounded sequence of changing queue generations.
   [Census](../../compass_bell_seven_sound/census/README.md) puts true exhaustion
   at one command index per length and rejects false empty contacts
   with a second physical test. Remove the planned index and the
   duplicate test.
5. Determine whether the [autonomous site-3 receiver](../../quick_stop/free_boundary/README.md)
   has a uniform deadline. A single missed index would give a finite
   bound. Arbitrarily distant single-cell control over the existence
   of a break would exclude that bound. An unlimited clock would
   still need to receive the actual tag halt.

The earlier experiments below isolate individual parts of the problem.

* [Runway](../../watch_head_canal/runway/README.md) orders four distinct first
  reports at the same two sites. Even a veto at an earlier miss can
  suppress every report. [Restoration](../../watch_head_canal/runway_full/README.md)
  shows why individual vetoes alone cannot prove faithful detection.
* [Duet](../../compass_queue/flare_retry_duet/README.md) sends two separate reports to
  one thirteen-cell window. [Mast](../../hidden_tile/mast/README.md) remembers a
  generated mark forever. In both cases the number of opportunities
  to capture new data is bounded.
  [Leading zero pairs](../../compass_queue/flare_runway_zero/README.md) can
  postpone Runway indefinitely across inputs. The external reader
  changes its calibration once and every prefix has a known length.
* [Harbor](../../compass_bell/seven_harbor/README.md) has infinitely many fresh
  trials with stationary output. Its single bit alternates. The proof
  matches the ordered choices of a restricted Bell source. Both
  starts lead to a report. Find a mechanism that uses unbounded
  generated data and permits permanent silence.

| Construction | Verified | Still required |
| --- | --- | --- |
| [Bell](../../compass_bell/overview/README.md), the extended Ring | Any table and input in the finite patch. At each genuine launch, adjacent bits feed a one-tick gate for the marked event. The output row encodes the whole program, phase and tape. | Suppress spurious pulses at other times. Even an empty input can produce the same signal. |
| [Queue](../../compass_queue/overview/README.md) | Any table and input in the finite patch. A [modified layout](../../compass_queue/station/README.md) sends a generated symbol to an exact stationary alarm. The [011 program](../../compass_queue/mask/README.md) has a stationary alarm for every finite input. | Replace the prepared contact time with a trigger valid for arbitrarily late events on a universal source. |

**Two tests to combine.** [Growth](../../watch_head_canal/lane_growth/README.md)
starts with the two real Queue taps and a common background. Only one
of the four tapes has a first mark, after two generations. The negative
inputs include two growing sources. The receiver is already locked by
tick 63810 on both. [Retry](../../compass_queue/flare_retry/README.md) allows two
different successful visits without an inverse strip. Its
[moving reader](../../compass_queue/flare_retry_tags/README.md) loses every report
after a generated-head edit while the stationary receiver still fires.
Seek a fixed alarm that depends on the later head, with arbitrarily many
real missed visits. The source must choose the successful visit.

**Check the quiet cases first.** The [Drum gate](../../hidden_tile/drum_full/README.md)
recognizes all unmasked changes. That includes too many events. The
[decision theorem](../../hidden_tile/drum_decision/README.md) excludes this exact
protected configuration for Queue. The parallel [Bell route](../../compass_bell/seven_spring/README.md)
can deliver a moving state repeatedly on a periodic supply. Couple
the state to a changing next command and a fixed alarm.

**A constraint on physical return times.** [East](../../watch_head_canal/east/README.md)
and [Speed](../../watch_head_canal/speed/README.md) prove that a fixed detector
cannot keep meeting the genuine Fast Queue tap on one periodic-tail
installation. A causal reply from some marked tap on every positive
input within a computable allowance plus any rational fraction
strictly below 3/7 of elapsed time would decide the source problem.
Seek a longer autonomous westward trip or start the computation
before the actual launch. [Beacon](../../compass_queue/flare_beacon/README.md)
makes the return on two inputs, with different lower strips.
[Echo](../../watch_head_canal/dock_echo/README.md) reaches a generated one after
two misses. Neither result provides indefinitely many live tests.

**Where the next physical link is needed.** [Queue priority](../../watch_head_canal/priority/README.md)
accepts the first of two possible marked heads under one fixed
controller. The [timing obstruction](../../watch_head_canal/age/README.md)
rules out aligning a generated positive and a distinct negative
at the same natural command boundary with equal clock periods
on a fixed table. Octal digits of the elapsed strobe count reveal
the consumed prefix. Concentrate on circuits whose contact time
is chosen by the evolving data.

[Two Queue taps](../../compass_queue/flare_twin/README.md) can supply both
sum and carry to a register. A [generated promotion](../../forward_loom/feed/README.md)
can also drive that register. The [full Relay classification](../../forward_loom/relay_all/README.md)
uses an auxiliary launcher on some tapes. The [Bell edge](../../compass_bell/seven_edge/README.md)
provides infinitely many vetoes and arbitrarily late positives.
[Dial](../../compass_bell/crest_dial/README.md) gives exact stationary timing
for a finite list of comparisons. A general solution needs fresh
tests whose operands arise from earlier writes, including when
the stopping time cannot be bounded from the input.


**A nonregular table on all inputs.** [The sparse 14-phase
program](../../general/sparse_tag/README.md) has a stationary 13-site pattern for every
finite binary tape. A finite automaton reading the source tape
cannot recognize its marked inputs. Its installer extracts sign
lists and lays out all pairwise XORs within each list. Rule 30
makes the population comparison. A [linear alternative](../../../Rule30/SparseTagLinear.lean)
uses [successive literal comparisons](../../hidden_tile/curtain/README.md) with
one 171-site detector. On either layout the source must report
within [⌊log₂ n⌋ + 3 passes](../../../Rule30/SparseTagHorizon.lean) or stay silent
forever. This table is decidable. We still
need a mechanism that works when the tests themselves depend on
an unbounded history of earlier results.

[The archived installation](../../general/sparse_tag_frames/README.md) now meets the
full construction interface for this nonregular language. Its
independent reader infers elapsed time and original input from
a finite window and computes the padded frame externally. The
stationary alarm still uses only 13 actual cells, every tick.
No first-report depth is supplied to the encoder.

**How close is the reader?** On Queue, a [fixed scan with one external
counter](../../general/one_counter/README.md) recognizes any marked table on all inputs.
It processes the physical rows in order without steering. Each row
can be arbitrarily wide and the counter is unbounded. Alternatively,
[one moving pair and three
walkers](../../compass/axle/README.md) recognize marked ones and tape exhaustion.
With [a different arrangement](../../forward/witness/README.md), an empty tape can
be detected every tick after setup by testing a walker's return to the
origin and two cells at the front. On [Bell](../../forward/bell/README.md) a moving
pair, a temporary scout and a timing walker identify the three-tick
readings that matter. All these readers use unbounded positions and
communication across arbitrary distances. None changes the cells.

**Bell without a launch schedule.** [Crest](../../compass_bell/crest/README.md)
follows the actual rows in order and tests a stationary pair during
each candidate opening. It covers all tables via Drain. Its external
addresses, saved records and test durations can grow without bound.
In one example the same moving row appears at both a genuine pulse
and a false one. A later address must be selected by the physics.

**An alarm without a prepared capture time.** [Sentry](../../watch_head/sentry/README.md)
waits through 861 cycles and distinguishes a generated one from
permanent silence with a fixed pair. Its proof covers a copy program
on two one-bit inputs. Extend this recognition to a universal table
and every finite input, including arbitrarily late first marks.

A [second guard](../../watch_head/sieve/README.md) on this copy layout now rejects
the first positive contact, rearms and reports at tick 24,676. The
negative case produces a similar pulse and stays silent forever.

**A receiver that stays ready.** [Rearm](../../watch_head/rearm/README.md) resets
every 20 ticks even after a report. The entire eastern continuation
past site 9 is free. Any live command interval in a general Queue
mount contains a sample. The unguarded receiver also reports at
tick 1,296 on an unmarked one-bit input. A cutoff fixes three short
cases. The next goal is to qualify samples from the command itself
and preserve the renewal for an unknown number of commands.

[A seven-tick Bell receiver](../../compass_bell/seven/README.md) listens to
three cells of a growing word. Each rejected request restores the
entrance, with no extra prepared material consumed by the receiver.
A 19-bit example waits through 527 rejections. A [fixed cyclic
tag program](../../compass_bell/seven_source/README.md) now generates these
decisions using a growing clock. The tag program was designed
around the receiver. Neither an infinite silent input nor unbounded
accepted latencies have been established for that recurrence.
Test its dynamics independently before seeking a universal encoding.

**One clock on both branches.** [Common](../../watch_head_canal/common/README.md)
uses a recurring thirteen-tick receiver on two three-bit inputs
that differ in one physical cell. The last initial head at tick 54
controls a release after 38 rejections or permanent silence. Both
trajectories have the same two prior zero pops. Add earlier writes
without preparing different receiver schedules for the two outcomes.

**Transmission without a time limit.** [Canal](../../watch_head_canal/overview/README.md)
sends a generated Queue write through any number n of identical
relays. The pair at sites 0 and 1 first reads 01 at tick 1,142+129n.
The empty tape, 0 and a separate orbit with one generated cell
changed all stay silent forever. The transmitter still handles
only the empty and one-bit tapes. Increase the number of commands
before the mark while keeping the relays independent of the sender.

[Stream](../../watch_head_canal/stream/README.md) lets the queue complete
arbitrarily many writes while this packet travels. The first mark
is still on command one. [Two interventions](../../watch_head_canal/gate/README.md)
can recreate the sender's local 01 at the right instant while
the next station stays silent forever. A pair alone does not
certify a transmitted packet.

[Two full generations](../../watch_head_canal/parity/README.md) now lead to a
genuine Queue write, followed by a fixed alarm after any requested
relay distance. For a binary word of length L with H ones there
are 12L+2H+6 commands before the selected inspection. The newly
written bit triggers the alarm exactly for odd H. Changing just
that cell at inspection reverses the outcome. Two passes over the
initial input still determine when to open the receiver. Replace
this timing calculation with a gate driven by each command.

**Unbounded generations on one clock.** [Layers](../../watch_head_canal/layers/README.md)
expands the four-phase inputs by mapping 0 to 0100 and 1 to 0001.
Each expansion adds one full generation of genuine Queue launches
before the final test. The layout recovers the expansion depth
from the input length. [Growth](../../compass_queue/flare_growth/README.md)
uses a different four-phase program. For each depth d the first
mark follows d+1 generations, or the queue grows forever and the
fixed alarm stays silent. Both receivers are timed for a selected
visit. The immediate goal is to repeat a qualified test without
knowing which visit matters.

A [different detector for Growth](../../compass_queue/flare_growth_switch/README.md)
works on every binary input. It computes a regular property of the
tape with one three-state command per bit. The fixed alarm works
without a prepared visit. The moving Queue in the preceding
construction and this finite-state detector run on different
installations. [Couple](../../compass_queue/flare_couple/README.md) now puts
both on one row. Its delayed variant ensures a genuine first mark
precedes every positive alarm. The register still receives its own
copy of the input. The earlier mark has no proved causal role.
Make the launch itself control the register.

**First mark after generation.** The [four-tick clock](../../compass_queue/fast/README.md)
supports a [two-entry Sentry](../../watch_head/first/README.md) with an unmarked
first phase. The fixed pair at 0 and 1 recognizes every tape through
length two. Changing the generated one on input 1 suppresses the
alarm. For 10 a prior write can control the alarm, but the later marked
site cannot reach it before it fires.

**A productive unmarked orbit.** A [second program](../../watch_head/cycle/README.md)
with instructions 10 and 00 generates the first mark on tape 1.
The same receiver remains silent while tape 10 cycles and rewrites
forever. Inverting the head at the first mark suppresses every
positive in the seven-tape family. The quiet receiver seals early.
Next require an unbounded series of genuine misses after which a
mark can still reach the detector.

A [recurring guard](../../watch_head/sieve_driven/README.md) rejects four contacts
before accepting a generated mark. Its abstract proof allows any
number of returns subject to local prefix conditions. Prove these
conditions on all physical histories of a universal program.
A [substitution family](../../watch_head/sieve_blocks/README.md) now makes any
number n of nonempty appends before reaching the same final test.
Every block restores the whole moving row after 48 ticks. The encoder
knows n and which single bit will survive. Remove that dependence.

[Twin](../../watch_head/twin/README.md) replaces that singleton with two independent
source letters. They can be arbitrarily far apart. A single nine-cell
detector recognizes the OR of their generated writes. The length still
sets the return time. The next test is to keep this guard available
for a variable number of candidate writes at the same length.

A [hidden tile](../../hidden_tile/overview/README.md) also qualifies a launch by a stored
bit over arbitrary distances. Its lower receiver is calibrated to
the distance. [A relay](../../hidden_tile/relay/README.md) reads successive stored
bits under any suffix. Its tape is read-only. Seek qualification without
knowing the contact time. A [half-adder](../../hidden_tile/adder/README.md) now
feeds its sum into a later interaction with a third label. The circuit
still has fixed depth. [Its stationary extension](../../hidden_tile/watch/README.md)
recognizes a one written by an earlier generated one. Flipping the
last source bit changes a unique mark into endless growth with no
alarm. The only possible report time is still known from the length.

**Comparing unbounded inputs.** [Shutter](../../forward_loom/shutter/README.md)
compares two independently encoded counters. A fixed time word at one
site detects n < m even though both branches produce a pulse there.
The alarm language on these inputs is nonregular. This reduction
uses a special lifting of Trim. Extend it to a tape on which each
comparison changes the operands of a subsequent comparison.

A [returning packet](../../forward_loom/toggle/README.md) carries a bit that
changes on every crossing. On a [family of Trim tapes](../../forward_loom/alternating/README.md)
two levels n and m decrease while the packet bit alternates. A
stationary detector reports at 832+286n if n is smaller or both
levels equal the same even number. Odd ties keep rewriting in
silence. The installer computes the two levels independently.

[A tied population test](../../hidden_tile/restart/README.md) now physically
installs the next comparison. One arbitrary record can be followed
by an unbounded list of records up to four bits each. Extend the
quiet transition proof to later records of arbitrary length.
[Carry-save arithmetic](../../hidden_tile/carry/README.md) in the installer
does permit arbitrarily long later records at linear total cost in
space. It reduces them to shorter columns for physical comparison.
Seek the same result using only literal later packets.

**Rearming on a miss.** [A six-command table](../../compass_bell/digits/README.md)
compares regenerated counts one binary digit at a time. Equal counts
loop forever. The first physical implementation compares the two
counts directly. A separate [XOR station](../../compass_bell/xor/README.md) checks
any list of literal pairs. It resets on a miss and continues with
the rest of the program intact. On [any list of records](../../compass_bell/batch/README.md)
the fixed pair reports a first mark at step j on tick 100j+1.
All operand digits are preloaded. Seek a way to obtain these bits
from each evolving queue in time for the next test. A [two-gate
example](../../compass_bell/reuse/README.md) uses the same recovered bit in a
later comparison. The number of comparisons is fixed. All
[256 ternary functions](../../compass_bell/ternary/README.md) now work at the same
operand sites. A moving register carries one input and the result
through an arbitrary preset number of turns before release.

[Reflect](../../compass_bell/reflect/README.md) generalizes a single record to
arbitrary sequences of data and separators. Its signed rank halves
at each successful return. A two-cell detector handles the resulting
nonregular language with two lengths prepared before the run.
Different queues can still have the same pair of lengths.
[A second layout](../../hidden_tile/balance/README.md) prepares no counts. Each
of the quadratically many position pairs selects a fixed packet
using the XOR of two signs. Rule 30 performs the population test.
[A linear layout](../../hidden_tile/difference/README.md) gives each bit one
independent block. The fixed word `010101101` at sites −11 through
−3 reports both sides of a threshold. Too few ones produce an early
pulse and too many produce a delayed contact. An exact tie pins a
stripe across the detector forever. Duplicating each bit and setting
the threshold to the original length tests for unequal populations.
The length still determines a deadline for every possible report.
On [two literal fields](../../general/sparse_tag/README.md#one-packet-per-free-bit) of
length n, use a single 8,280-cell packet per free bit. Even a
length-specific scanner reading the entire installed patch once
needs at least n+1 states. The same bound holds on the source.

[Five-state programs](../../compass_bell/five/README.md) implement any finite
Boolean formula with a stationary alarm, using a register and a
controller prepared for all occurrences. All 3,125 functions from
the five states to themselves now have scripts of equal size.
An [alternative layout](../../compass_bell/five_wire/README.md) only uses
constants and copies of one input bit or its complement at each
site. Its controller grows exponentially in the instruction count.
Find a way to generate the next instruction on demand from the state of the queue.

**An arbitrary table at a selected command.** [Focus](../../compass_queue/flare_focus/README.md)
takes a count k of initial bits to process. With k no larger than
the input, its stationary four-cell alarm reports exactly when that
command is marked. Processing the entire initial tape can therefore
test a generated head. With k fixed, the timing ignores all remaining
input bits. The earlier Queue launches and the selected one share
a single uninterrupted clock. Timing and space can be exponential.
A particular selector works on all 15 tapes through length three
for a four-phase program. It misses `1010`. Remove the need to
select one command in advance.

A [three-state register](../../forward_loom/switch/README.md) now supports
all 27 transformations in any finite order. Each costs 312 ticks,
and the rewritten state travels into the next command. Find a way
to generate these commands from the current tape. In [a four-rule
program](../../forward_loom/pair/README.md), the register carries the parity
of earlier writes. A single changed cell can reverse the final
verdict. The compiler still prepares two literal passes.
[Empty](../../forward_loom/empty/README.md) recognizes actual tape exhaustion
for that same program on all inputs, using a distinct installation.
All four combinations of marking and exhaustion occur.

**Arbitrarily many zero commands.** A [Flare receiver](../../compass_queue/flare_prefix/README.md)
recognizes the two-command program on the empty input and on every tape
of zeros followed by a single bit. When the number t of leading zeros
is even, a final one produces the first genuine mark at tick t+196.
Flipping that physical write delays the report by 1,727 ticks. The
initial layout depends on t. Replace this prepared delay with a
sequence of tests that survives earlier writes.

**A generated mark after writes.** [Relay](../../compass_queue/flare_relay/README.md)
allows an unbounded number of appends before a generated first mark.
An equal-length negative keeps writing forever without reporting.
The initial prefix is built backwards using its length. The three
bits transferred to the Queue come from the ends of the input. The
test still needs a way to qualify the next launch when the history
cannot be inferred from the layout.

[Switch](../../compass_queue/flare_switch/README.md) gives Relay a stronger causal
test. Inverting a single tap at the generated head suppresses every
later alarm on the positive branch. The corresponding edit makes
the infinite negative report. The same 17-bit guard works with
arbitrary upper data, provided its time and alignment are prepared.
A finite horizon for one such guard rules out simply waiting longer.

[Port](../../compass_queue/flare_port/README.md) locates a two-input NOR inside
each rejected wait on Switch. At the base alignment, replacing the
upper suffix with one starting in 00 causes the first report 30 ticks
later. Each other pair restores the entrance in one tick. This
intervention tests the receiver. Connecting the two inputs to a
live command with no prepared alignment is still open.

A [direct Queue driver](../../compass_queue/flare_nor/README.md) supplies
the two NOR inputs after a promotion. For this four-phase program
a report implies a genuine mark on every tape. The converse fails
on 01. A second construction recognizes longer tapes after a
prefix prepared from their length and two input bits.

[Valve](../../forward_loom/valve/README.md) adds a physical closing signal to
the original Relay. Two stationary alarms agree, 26 ticks apart.
The receiver can miss repeatedly while retaining the updated state.
In one diagnostic a former 352-tick delay becomes permanent silence.
The closing time still comes from the input length. A general guard
must allow late writes whose times are unknown at installation.

A [two-cell register](../../forward_loom/register/README.md) on the same line
can reject a five-sample pulse and accept its next occurrence.
The two outcomes occur on one orbit, three rounds apart. The update
rule holds under arbitrary continuations. A source still has to
supply the right pulses on every round.

[Memory](../../forward_loom/memory/README.md) follows a promoted head through
a second write to a physical memory cell. A detector 300 ticks
later can be suppressed by changing that cell alone. This still
uses a cutoff set from the source length.

**A local Bell signal.** [Station](../../compass_bell/crest_station/README.md)
distinguishes two inputs with one varying site. A generated mark
controls a stationary pair after 15 earlier raw pulses. Inverting
a single cell at the mark reverses the answer in both directions.
The state decoder uses a common external schedule for these bounded
tapes. The physical pair needs no timetable. [Crest Relay](../../compass_bell/crest_relay/README.md)
covers a separate unbounded family for the three commands 1, 1 and 01.
At length 3n+1, one fixed layout permits n+1 different first-mark times
and a productive silent tape. Each variable letter controls one raw
site. The first anomaly in those letters determines the verdict.
The fixed guard listens continuously. The external proof reader uses
a distant clock marker to recover source states. Extend beyond the
grammar of b01 blocks. A proved alias shows why this exact layout
cannot cover every tape.

**All inputs of one table.** [Ribbon](../../compass_bell/crest_ribbon/README.md)
repairs the alias for the three-rule program 1, 1, 01. On every
binary tape, site 17 carries the actual phase-one head at a live
comparison. The five cells at 13 through 17 report 11101 on the
first marked command. Four other cells report 29 ticks later.
Either detector works alone. A separate external proof recovers
the input and elapsed time from the full row. Two finite-state
passes over the input suffice to prepare the needed pairs for
this table. Find a way to generate those pairs during execution
for a universal program.

[Growth](../../compass_bell/crest_growth/README.md) extends the same detectors to
an infinite family of tables. On silent runs a repeated triple can
grow by any fixed number of copies every three commands. One changed
input bit can lead to an arbitrarily late generated mark. The growth
is repetitive. Seek independent data in the returning symbols.

[Phase-aligned tables](../../compass_bell/crest_aligned/README.md) allow any
number of rules, any marked phase and every finite input. The
unmarked rules must append whole multiples of the period. A finite
graph then bounds the first reporting generation. That reasoning
breaks down when past writes decide future phase alignment.
A [chain of aligned rules](../../compass_bell/crest_chain/README.md) takes
exponentially many commands to its first mark, or doubles the tape
forever. The length of the chain is fixed by the program.

[The padded construction](../../compass_bell/crest_padded/README.md) supplies
the full Lean interface for this aligned family. Either of two
different stationary detectors works on its own. A [separate
decoder](../../compass_bell/crest_scope/README.md) recovers the original input
and elapsed depth from a finite window, then computes the source
frame externally. Its window and work can grow without bound.
[Projection](../../compass_bell/crest_projection/README.md) now decodes each
slot independently by its path through the padded records. This
removes source replay from the reader for the aligned family.
The initial installation uses the aligned phase graph and a slot
for every candidate. General phase drift still needs a new method.

[Uniform residues](../../compass_bell/crest_uniform/README.md) allow phase
drift. Each unmarked appendant has the same length residue as the
others, and all have the same residue for the number of ones. A
four-coordinate finite graph then tracks each potential ancestor.
One program doubles its ones forever on input 10 and reports a
generated mark on input 01. The graph still bounds reporting depth.
[Drift](../../compass_bell/crest_drift/README.md) decodes each frame slot
directly for both the pilot and the uniform family. The separate
reader follows the history of one position per requested slot.

**Two tests on unbounded inputs.** [Aperture](../../compass_bell/aperture/README.md)
reports the first generated mark of a five-command family at exactly
six times its source step plus one. A [Loom circuit](../../forward_loom/latch/README.md)
decides the marked language of a different three-command program on
all tapes, including a family that grows forever without marking.
Both reduce to finite tests of input positions. To extend these results,
make the next qualified test depend on the current tape through
arbitrarily many rounds of writing and reading.

**A halt routine.** [Drain](../../general/drain/README.md) compiles any marked table into
one that presents a unique final one and empties exactly on a source
mark. This holds even if the unmarked source runs out of data.
[Join](../../forward/join/README.md) now needs only two labelled probes meeting
on a zero. The four walkers that steer them can still range
arbitrarily far apart. [Duo](../../compass/duo/README.md) gives another continuous
alarm with external positions. Replace that steering with a physical
interaction, or give a local test that identifies the one genuine
terminal opening.

**A persistent flag.** [Siren](../../compass/siren/README.md) compiles any marked
table to a queue that writes `0110` at its first marked one. Every
subsequent logical tape contains `11`. Each flag produces two more.
At a qualified write one physical bit reports the flag. Connect this
bit to a station that stays silent between valid writes, including
arbitrarily late writes.

**A halt register.** The simulator can stop on a single positive
reading of an exact test. A different [growing word machine](../../quick_library/steer_signal/README.md)
uses three samples of site zero, at offsets 0, 1 and 11. It reports
precisely when the controller turns. A [ten-cell detector](../../quick_library/pace/README.md)
recognizes when a finite scan makes enough high choices. The remaining
challenge is to connect a continuously armed detector to a universal
source.

**Can the signal be checked on a single row?** [Seal](../../compass/seal/README.md)
does this for every program and input on Bell. It measures both
absolute edges and reads one gate bit. The distances encode a candidate
history. Two forward cursors verify it. The result is exact, including
the order of all commands, without a supplied observation schedule.
The verification still performs an unbounded computation, even with
a [forward scan of binary measurements](../../compass/seal_scan/README.md). A
[control experiment](../../compass/seal_control/README.md) gives the reader an
expanding solid interval and a stationary stripe. It accepts the same
events at the same ticks. The raw gate follows a 13-tick cycle.

**What to keep from the original Ring.** The [three-entry layout](../../compass/ring/README.md)
has a [returning cursor](../../compass/shuttle/README.md) and [two sensors](../../compass/beam/README.md)
that replace a saved strip of tape. But marked reachability for
[every three-entry program is decidable](../../compass/triad/README.md). The first
marked pass has a [logarithmic bound](../../compass/trim/README.md) in the initial
number of ones. We also know [exactly when the language is regular](../../compass/study_class/README.md).
Use Bell for arbitrary programs.

**Where to look for an alarm.** [Cook's halt words](../../general/cook/README.md) motivate a
direct test. At fixed program the installed layouts have the same set
of finite spatial and temporal words for every input. This holds even
across different programs on Bell. The [moving edge](../../compass/ring_window/README.md)
can lose all information about a marked event. Adding a [finite clock](../../general/cook_clock/README.md)
to a test of the current moving row still gives a decidable language.
Even [arbitrary finite memory](../../general/cook_monitor/README.md) between observations
of that entire row cannot recognize a universal halting language.
On the [prescribed logarithmic walk](../../transit/stride/README.md), every
continuously armed local test of fixed size fails on the original layouts.
[Speed bounds](../../transit/bracket/README.md) exclude other tests near the front.
Try an absolute site or change the encoding so that different inputs
can produce different local signals. An [active word](../../watch_head/beacon/README.md)
can already separate histories at both fronts of a four-entry queue.
Every bit can influence whether the queue drains or grows without bound.

**Output at a marked launch.** [One width measurement](../../compass/span/README.md)
recovers the phase and tape on Queue and Ring. It works through the
first strobe interval. A marked step can also be inverted given the
next launch. On [Bell](../../../Rule30/CompassBellOutput.lean) the measurement
also recovers the program from the gate output row. No earlier rows
are needed. A [single moving path](../../forward/slice/README.md) follows Queue
with at most three observations per depth. A [three-timer reader](../../forward/delay/README.md)
uses relative delays. A [pair of pulse timers](../../forward/pulse/README.md)
avoids an input length measurement. The timers can grow without bound.
On a four-entry nonregular example, [three cursors](../../compass_bell/half/README.md)
or [two cursors](../../compass_bell/tandem/README.md) suffice for all binary inputs.
For any fixed table, [two forward cursors on Bell](../../compass_bell/duet/README.md)
use records of increasingly long blank runs. [Two views on Queue](../../forward/duet/README.md)
use a regular test of a right half-row. Both require access to rows
that can be arbitrarily far apart in time. [Three one-cell heads](../../compass_bell/heads/README.md)
can follow Bell without measuring coordinates. On Queue the
[simultaneous reader](../../forward/bounce/README.md) eliminates the time separation.
It still uses an unbounded suffix test and a walker whose position
stores information.

**Two counters.** A [recurring comparison](../../watch_head/equity/README.md)
now selects the amount to increment. When U is larger, V gains one
in 46 ticks. At equality, U gains one or two in 3,818 ticks. The next
comparison reads both changed values. The initial difference can be
arbitrarily large. From the first equality onward it never exceeds two.
The shared clock and sequential commands restrict these counters.
A [one-tick connection](../../watch_head/fork/README.md) lets a zero test start a
second computation while the original count remains readable. This
still needs fresh space for each comparison.

Try to regenerate arbitrarily large differences under control of an
earlier write. Prove that a single layout supports a decrement of either
number and a genuine branch at zero while preserving the other. A
[separate comparison](../../watch_head/feed/README.md) already controls growth
of a fifth amount. The [signed timing counter](../../quad/tally/README.md) can
increase and decrease on a prepared schedule.
The [unit transfer](../../watch_head/split/README.md), [coupled countdown](../../compass/borrow/README.md)
and [word-wide zero test](../../compass/pulse/README.md) give useful partial operations.

**Cyclic tags.** A [16-tick selector](../../watch_head/mux/README.md) uses its
last write to choose the next address. A [remote command](../../quad/rhythm/README.md)
can issue a word test or a write while preserving the remaining program.
Let a head bit and phase choose an appendant. After one pass the resulting
records must supply the next input, including zeros and gaps.

**One detector ruled out.** The [hexadecimal word machine](../../general/watched/README.md)
can grow forever. Yet with its exact period-seven left half and
stationary `01` at sites 0 and 1, [the first hit is uniformly
bounded](../../watch/deadline/README.md) for every right half, even an infinite
one. Changing the word alone cannot implement arbitrary halting.
A different [growing word](../../quick_library/steer_word/README.md) chooses
when to turn a reader back toward a fixed comparison. During its
advance a [newly written bit](../../motor/loop/README.md) can decide whether a
92-cell controller resets. A [three-input experiment](../../motor/triple/README.md)
uses a fresh result beyond another full reset. The next challenge is
to preserve a usable encoding of the operands for arbitrarily many resets.

**Can a gate address its own history?** Every 14 ticks a
[three-input gate](../../general/port_write/README.md) combines its own answer with two
physical cells from growing storage. A change confined to input site
257 changes answer 95. The record retains the original data. An
external inverse recovers them together with the elapsed command count.
Find a family of physical tests addressing arbitrary depths while
leaving the other records available. Distant examples by themselves
give no such family. A [signed sum](../../quad/fetch/README.md) can now select
one record from an arbitrarily long prepared array, change a bit
and present the answer at a fixed site. Repeating that operation
on the updated array is open.

**One write chooses a later address.** In [Sweep](../../compass/sweep/README.md)
a new bit controls when a scan stops. Only the final selected record
changes. Its [ternary interpretation](../../compass/trit/README.md) admits
arbitrarily long runs of decrement and reload. Every pair of initial
ranks on one board eventually shares a future. This makes eventual
acceptance decidable for any fixed computable test of that moving
row. Input-dependent headers and absolute sites fall outside this
obstruction.

**Reading the carry again.** A
[carry scan](../../watch_head/contact/README.md) reaches an unbounded sequence
of addresses. It reads each visited digit, rewrites it and recovers the
written value at the next visit. The logical digits above the carry
are preserved. The operation is always increment. A separate
[zero-test chain](../../watch_head/zero/README.md) passes the result of one gate
into the next while preserving every unread field. Its length is
specified at initialization. A [bank of controllers](../../forward/wall/README.md)
adds one controller on each sweep and revisits every older one.
Each can use what it wrote locally. General communication between
those controllers remains open.

**The two-record test.** A [32-tick sweep](../../watch_head/choice/README.md)
alternates destinations. A [computed selector](../../watch_head/route/README.md)
uses a NAND to choose between the two records. A second sweep uses
the written value and restores both records. Its command repeats.
On a [growing tape](../../forward/storage/README.md) each written value selects
the next destination, while older writes stay unchanged. A separate
[traveling signal](../../quad/transfer/README.md) updates one command and uses
the answer to write an adjacent target without damaging the unread
suffix. Its next command is supplied in advance. The next test is
to turn those updated targets into commands for a later pass.
A [one-bit accumulator](../../quad/courier/README.md) and a
[two-bit stream](../../transit/stream/README.md) carry fresh results to the
next instruction while preserving the unread suffix. In both
layouts the command passes each record just once.

**A zero signal in either direction.** An [up/down register](../../compass/duplex/README.md)
represents any signed integer. Every 310 ticks it takes one step.
The same eleven fixed sites signal zero whichever direction was
selected initially. A [second register](../../compass/switch/README.md) can
reverse its own direction. Parity and a stored bit control that
decision. Its two reversals in four steps are periodic. A counter
program on this register still needs a branch on the full zero test.

**Branch on the entire word.** An [arbitrary-width subtraction](../../forward/borrow/README.md)
does use every digit. The zero flag for A decides whether to keep B
or subtract one from it. A and B have independent widths, and the
readings are serial. These are modular operations. Subsequent sweeps
replay the same operation on the same inputs.

**A test on the same register.** The [four-bit program](../../compass/four/README.md)
with key `4111` also drives [an unbounded count](../../compass/four_counter/README.md).
A [stationary seven-cell test](../../compass/four_alarm/README.md) accepts exactly
the positive initial counts at X = 1. First hits have no uniform time
bound. This predicate accepts multiple patterns. It tests the initial
count only. An instruction that tests the updated count and chooses
the next memory operation is still missing.

**One literal stop word.** A [signed register](../../compass/four_signed/README.md)
reaches (3, 0) exactly when sites 0 through 8 display `111001010`.
The input may have either sign. The complete state is determined
by an integer rank that advances by one each round. Its sign at
installation decides whether the run will ever report.

**Arbitrary separation followed by feedback.** The
[five-tick selector](../../watch_head/dispatch/README.md) receives two distant
operands and combines them without restricting the upper payload.
Only the first three gates have proved interpretations on the original
operands. A [920-tick loop](../../watch_head/overview/README.md) preserves the meaning of
one hidden address through every rewrite. Can we make such an address
depend on the previous gate?

**Next test for feedback.** The [2,270-tick loop](../../quad/shuttle/README.md)
now proves a store, reset, reload and NOR on every visit. The answer
becomes the next stored decision. On the first selection we can name
the logical operands. Later visits still take their data from raw cells
of the evolving row. Track which logical records those cells represent
and show that an update preserves the other records on every cycle.
Both initial choices now [return to a common gate](../../quad/shuttle_join/README.md).
A shorter [368-tick selector](../../quad/funnel/README.md) reads a fresh record
on every visit and retains a recoverable history. Show how a later
selector could itself address that history. Recovering it externally
only demonstrates that the information is still there.

The [four transfers](../../quad/command_relay/README.md) test preservation in
initially blank space. A different [reader](../../watch/ray/README.md) distinguishes
generated records even when they agree to any prescribed finite depth.
Its preparation depends on the pair of histories. Can a stored decision
choose how far to scan, then restore the reader to use the result again?
A proof would need a common representation for that reader, its control
and all the records that a later instruction might use.

**A fixed controller and a growing register.** All four-state
[finite automata](../../general/duet_clock/README.md) have the same action clock and
periodic backgrounds. The [shorter compiler](../../watch/duet/README.md) can
keep both registers in use forever with a program-dependent wall.
In another layout [two stored bits](../../quad/command_pair/README.md) return to
one gate after the flag has been cleared. This gives a finite test
for an invariant where computed answers are written, retained and
read back as operands. A map on four states alone cannot close it.

A growing [readback array](../../compass/parallel/README.md) gives independent
physical copies of old answers. A second [arithmetic array](../../general/ring_scan/README.md)
can add at arbitrary widths. The known schedules use very long waits
and external addresses. A universal construction would have to select
its own operands. The [action classification](../../transit/actions/README.md)
separates freely controlled programs from a [physical coverage test](../../transit/entropy/README.md).

**Two arbitrary gates on one run.** We can now write A and B,
sample G(A,B) at a stationary site, supply a fresh C and evaluate
F(G(A,B),C) there for [all 256 gate pairs](../../general/scanner_chain/README.md).
The old answer can be varied independently of every other cell at
the intermediate tick. A [label](../../compass/write/README.md) gives exact
detection of the final answer throughout the infinite run.

The next step on this path is an invariant on the data word after
a command. It must allow composition with the next gate on reachable
states without access to the future answers. Compare the [cyclic
instructions](../../quad/command/README.md), [delayed recovery](../../quad/command_recall/README.md)
and [returning speed selector](../../watch/relay_cycle/README.md). None supplies
the general memory invariant yet. In a separate route the
[register cost bound](../../transit/cost/README.md) and
[divisor test](../../transit/multiple/README.md) constrain complete action coverage.

**A second stationary machine.** The [scanner](../../compass/scanner/README.md)
returns to the same sites every 2,634 ticks on fixed ultimately periodic
tails. Its three-cell read sets a counter, then the count returns to one.
Changing a computed cell can change the next three operands. Every old
result has an address in the growing word and a mathematical decoder.
The full Lean check covers [all 4,096 initial twelve-bit readings](../../general/scanner_search/README.md). The open step is for the machine to select and reuse old
results at unbounded depths. A [temporary write](../../general/fetch/README.md) separately
shows how a copied operand can affect arbitrarily many later commands.

**What the latest results connect.** A [stationary comparator](../../general/junction/README.md)
reads two independently encoded lengths on a fixed period-101
background. At the first of three report words it knows the order.
Four more ticks put equality at site 3. A bounded summary of the
first input cannot reproduce this bit for every second input.
Under k ≤ n a prepared receiver turns the bit into a new counter and
runs any supplied Compass program. All pairs retain the original order
and equality result.

A [delayed XOR](../../compass/feedback/README.md) can also start a counter.
A [running marker](../../watch/fifteen/README.md) affects the time of its next read.
A [third layout](../../watch/stagger/README.md) uses one decision for the next
decrement and the later operand. [Four subtractions](../../general/four/README.md) on
the same binary digits still share a single borrow into the high
part. [Two copies of a prior result](../../quad/carry/README.md) can reach the
next controller. [A gate at any distance](../../quick/jump/README.md) can select
the timing of a return.

The priority is to establish a repeatable update that can reuse
arbitrarily much of the growing data on one orbit. A periodic
controller that reads a computed result can help if that result
keeps selecting meaningful operations on the stored data. We need
a proof that this suffices to simulate a known universal system.

**A separate controllability problem.** For the frame moving right
one site per tick, [Lean reduces](../../transit/parity/README.md) control of all
finite widths to the existence of an odd-time return of every binary
prefix. A different finite extension and time can be used for each
prefix. The finite checks include every word through width 32.
Requiring every seed at every sufficiently large order to have an
odd period is too strong. Even a positive solution of the prefix
question would leave autonomous control and detection open.

**A new counter route.** The [unary counter](../../watch/unary/README.md) is a
second interpretation of the period-seven machine. An exact count of
initial seven-cell blocks can change every four ticks. Subtraction at
zero gives the existing two-site alarm. A family of 256 programs
supplies a single signed update to an arbitrary starting count together
with a separate output bit. A special release starting at one uses the
distinction between zero and two in a later NAND.

The next test is to recover a configuration that accepts a second
signed command on **every** continuing branch. The branch must
preserve all unread data, work at arbitrary depth and direct the next
operation. Two independent counters and a finite instruction pointer
with a reliable zero branch would suffice for the counter route.

The [two-counter results](../../two/counter/README.md) now cover every finite
table with an external observation schedule. Both the table and
registers are read from the evolving row. For restricted programs,
[repeated halving](../../two/halve/README.md) and [live zero feedback](../../two_feedback/full/README.md)
have fixed stationary alarms. The challenge is to obtain both
properties for a universal program. A bounded moving strip provably
cannot distinguish all inputs of the stored-program encoding.

Three results give concrete targets for combining the two properties.
[All 6,561 decisions](../../double_tape/three_short/README.md) on a live label and
two flags now take 4,444 ticks at a stationary controller. A computed
[number of X debits](../../double_tape/three_transfer/README.md) controls Y at that
controller. [An infinite sequence of binary jobs](../../two/renew_pipeline/README.md)
carries a result-dependent sign into fresh arithmetic. What remains is
to carry the full rewritten magnitudes into successive tests without
loading a fresh operand or choosing the number of visits in advance.

For a chosen finite horizon, [a five-state branching program](../../two/barrington/README.md)
handles arbitrary tables under a single fixed detector at every tick.
Each command takes 39 ticks and has one raw choice cell at launch.
The proof uses a balanced graph reachability formula. Even with a
quasipolynomial bound for fixed label count, each larger horizon
still needs a new installation.

A [serial update](../../two_six/alert/README.md) for any table now sends one
physical decision to a four-site receiver and to every updated digit.
It still needs external loading between instructions and observes a
fixed deadline. In a separate construction [all 256 transfers](../../two_feedback/cross/README.md)
on a live pair of bits return to the same interface. The open step
is to make the live control update an unbounded register and reuse
that result to supply the next test.

Three other layouts isolate parts of the problem. [Two records](../../quad/remote/README.md)
return to a fixed detector after ten intervening reads. A
[result-controlled clock](../../quick/dispatch/README.md) advances in eight or
sixteen ticks according to the last NAND. A [chain of controlled
flips](../../general/dyadic_chain/README.md) feeds each physical answer to the next gate,
with operands selected by launch time. The proofs use different
encodings. Combining the capabilities requires a verified transition
between the physical layouts or a new construction within one of them.

**What has changed.** There are now two substantially different ways
to use the result of one gate as the operand of another.

- [Two marked instructions](../../quick/composition/README.md) cover all choices of
  first gate, second gate and retained input. Every ordinary run gives
  exactly two reports. A change at a single intermediate site supplies
  either operand value to the second gate. The clock is programmed to
  end reporting after a fixed number of ticks. Its alternating background
  makes this a finite construction.
- [Two traveling registers](../../general/traveling_pair/README.md) can run indefinitely.
  Each NAND uses two consecutive values of X. The loop by itself cycles
  through three pairs, and its observations move with the registers.
- [A second decoder](../../watch/dual/README.md) uses two independent earlier answers,
  with a stationary alarm. [A selector](../../general/switch_chain/README.md) can redirect
  every remaining address. The next test is whether an output can change
  a command that will itself be consumed on a later return.

**A completed return path.** A [fixed-cost load](../../watch/load/README.md) now
clears the accumulator, recovers any binary gate from the information
that survived farther right, and uses it in a new write. This happens
on one Rule 30 orbit with a common periodic left tail. A [program of
loads and tests](../../../Rule30/WatchBatch.lean) can stop early or continue.
The load uses literal operands prepared with the program. To advance
this route, replace those operands with values selected from earlier
writes, prove that unused records survive, and restore the interface
for another step.

**An indefinitely repeated transfer.** A separate [28-tick
construction](../../general/mini/README.md) uses the same two periodic tails for any
finite sequence of independently chosen targets. Each result becomes
the next input. After the list, the targets and controls are always
one. To make a queue, let a computed bit choose the next target or a
destination for a later read while keeping the remaining program and
data well formed.

In other layouts [freshly written bits](../../general/fresh_storage/README.md) affect
recurring gates, a [growing array](../../general/coupled_read/README.md) computes beside
independent old data, and a [return loop](../../general/sensor_orbit/README.md) reads the
evolving row every 373 ticks. These layouts do not yet share a clock
and encoding that lets a program direct successive writes to a growing
store.

A direct route to the source theorem starts with one complete pass over a cyclic tag tape.
A pass can rebuild the queue from left to right. The active phase,
the distinction between zero and padding, and every marked event must
survive into the next pass. The [book](https://rule30.computer/rule30-computer.pdf#page=139)
describes this route and four alternatives.

| Part of the argument | Status |
| --- | --- |
| Universal machine to a fixed cyclic tag program with a marked instruction | External theorem |
| Cyclic tag steps to padded passes, preserving every marked event | [Checked in Lean](../../../Rule30/Plan/Pass.lean) |
| Read after a clear, then write and test again | [Checked in Lean](../../watch/load/README.md) for arbitrary finite programs on one periodic wall |
| Sixteen simultaneous stored answers and a cell that controls a first report | [Checked in Lean](../../watch/store/README.md) including single-cell interventions |
| Stored target becomes next operand every 28 ticks | [Checked in Lean](../../general/mini/README.md) on fixed tails with a default 11 supply |
| All four-state maps with data-selected physical reads | [Checked in Lean](../../general/live_feedback/README.md) for all 256 maps |
| Eight-tick NAND with a transfer in every 17 rounds | [Checked in Lean](../../quick/activity/README.md) with two sharp bounds and [gate-selected clock positions](../../quick/choice/README.md) |
| Prescribed decisions on a returning control path | [Checked in Lean](../../general/sensor_synth/README.md) for all eight-bit traces and a delayed half-adder |
| An unbounded sequence of untouched destinations | [Checked in Lean](../../general/traveling_nand/README.md) for the output of NAND or implication |
| Alarms `0`, `1` and `11` on any periodic backgrounds | [Decidable in Lean](../../../Rule30/Plan/Probe.lean) |
| Exclusion of the current alternating left background | [Checked in Lean](../../../Rule30/Plan/Pinned.lean) |
| Five-cell pilot header, widths 1–6, left period up to 4 | [Ruled out in Lean](../../../Rule30/Plan/Header.lean) for an alarm within the header |
| Two-bit pilot layout with the two proposed clocks | [Ruled out in Lean](../../../Rule30/Plan/TwoBitPilot.lean) |
| Unbounded transport of arbitrary messages and clocked readout | [Checked in Lean](../../../Rule30/WireEncoding.lean) on a fixed periodic background |
| Arbitrary-precision counter and copying on two blank tails | [Checked in Lean](../../general/counter/README.md) with time-dependent moving readers |
| Finite lists of all binary Boolean instructions on two bits | [Checked in Lean](../../general/register/README.md) with a fixed periodic left tail |
| Arbitrary three-state automata with two raw readout cells | [Checked in Lean](../../general/packets/README.md) with at most five command packets per letter |
| Signed displacement controlled by a three-state machine | [Checked in Lean](../../general/weighted/README.md), including one fixed-site equality test at a scheduled tick |
| Scheduled zero test with an arbitrary packet continuation and a unary countdown | [Checked in Lean](../../general/zero/README.md). The test consumes the count. |
| Physical NAND of elapsed-time parity and the final control state | [Checked in Lean](../../../Rule30/PhaseGate.lean) at a sampled moving marker |
| Seven clock operations with phase-controlled delay and an indefinite two-speed loop | [Checked in Lean](../../general/clocks/README.md), including single-cell interventions |
| Equality modulo four, a timed conditional write and reusable clock storage | [Checked in Lean](../../../Rule30/ClockFour.lean) for any list of dwell counts and writes |
| Five-bit rolling memory and 16 simultaneous gates with a recoverable output history | [Checked in Lean](../../general/wake/README.md), including two feed-forward links |
| Two-input AND and a persistent NAND output with unrestricted right continuation | [Checked in Lean](../../../Rule30/Carrier.lean) |
| Arbitrary data with sustained doubling in a second source program | [Checked in Lean](../../../Rule30/Plan/Growth.lean) |
| Local window conditions sufficient for unbounded composition | [Checked in Lean](../../../Rule30/Plan/Windows.lean) |
| Indefinite one-bit write and reread after a conditional load | [Checked in Lean](../../general/loop/README.md), moving one cell left per three ticks |
| Moving two-bit commands, a three-bit counter and an encoded Toffoli | [Checked in Lean](../../moving/overview/README.md) for separate four-tick designs |
| Three rotations of a NAND queue with fixed readers | [Checked in Lean](../../general/feedback/README.md) for lengths 2 and 3, plus length 4 with an XOR reader |
| Bounds on pair alarms, edge readers, the NAND recurrence and exact two-neighbor tile arrays | [Checked in Lean](../../general/bounds/README.md) |
| Conditional tests of arbitrary integer polynomials, with an indefinitely repeating controller | [Checked in Lean](../../general/branches/README.md). The loop restores its operands and carries one flag. |
| Arbitrary finite Boolean formulas with only constants and copies of input bits | [Checked in Lean](../../general/five_pulse/README.md). Each formula has a finite, very large horizon. |
| A computed selector that controls the next physical encounter, indefinitely | [Checked in Lean](../../general/chain/README.md). Each command receives one bit. |
| All 256 three-input functions and all pairs of two-input gates on a specified wiring | [Checked in Lean](../../general/programmable/README.md). Four cycles always restore the two writable bits. |
| Conditional return path at every gate, parallel gate arrays and a delayed NAND link | [Checked in Lean](../../forward/overview/README.md) and [separate layouts](../../general/clock_tiles/README.md) with prewritten commands |
| Updates at every positive count or once at exit, and control of a later count | [Checked in Lean](../../general/control/README.md) on separate layouts |
| One initial defect producing unboundedly many recurrent digits with physical carries | [Checked in Lean](../../general/ruler/README.md). The sequence of visits is predetermined. |
| Repeated readback of arbitrary finite command rewrites | [Checked in Lean](../../general/nand_store/README.md). The changes are external diagnostic edits. |
| Two independent stored bits controlling a later gate at every digit | [Checked in Lean](../../general/ruler_return/README.md), including after arbitrarily many even visits. |
| Repeated two-bit banks at unboundedly many locations | [Checked in Lean](../../general/bank/README.md). Simultaneous independent data require initialization of a finite array. |
| Exact signed phases and arithmetic exits | [Checked in Lean](../../general/phase_memory/README.md). A continuation can test a nonnegative result. |
| Recurring outputs for all finite formulas | [Checked in Lean](../../general/seven/README.md) with constant cells, input bits and their complements. |
| All 8,192 possible four-cell actions of a boundary controller on a single clock | [Checked in Lean](../../general/actions/README.md). The observer chooses the samples. |
| A computed selector toggles one of two memory cells and a third cell reads the selected value | [Checked in Lean](../../general/selective/README.md) at every round. Two constant inputs determine the address sequence. |
| Static or cycling instructions on four data sites, including two downstream readers | [Checked in Lean](../../general/sequencer/README.md) with a two-tick step. |
| 4,096 conditional arithmetic programs on two writable registers | [Checked in Lean](../../general/coupled/README.md). One register always counts down. |
| A computed bit crosses between two banks and affects a recurring gate | [Checked in Lean](../../general/routed_writes/README.md) for one delivery. |
| Independent NOR writes and repeated reads at arbitrarily many addresses | [Checked in Lean](../../general/nor_sweeps/README.md) with observation times chosen externally. |
| Growing simultaneous copies and an expanding counter | [Checked in Lean](../../general/archive/README.md). Replacing the stored payload is an external intervention. |
| A continuously watched detector reports the first shared set bit and starts an unbounded register | [Checked in Lean](../../collision/chain/README.md) on fixed periodic tails. |
| A newly written bit in X selects the next Y destination. The selected Y value is read again. | [Checked in Lean](../../two/banks/README.md). All six live bits return within eight rounds. |
| Independently loaded pairs, with outputs controlling successive writes | [Checked in Lean](../../general/routed_tape/README.md) for one pass of any length. [Simultaneous snapshots](../../general/bank_snapshots/README.md) require enormous spacing. |
| A distant gate repeatedly writes a stored bit into another register | [Checked in Lean](../../general/recurrent/README.md) with overlapping signals and a four-state update. |
| NOR writes select a new destination and affect later NOR commands | [Checked in Lean](../../general/nor_handoff/README.md) on a single isolated 1. Fresh blocks repeat every 80 ticks. |
| A two-register conditional operation at every counter depth | [Checked in Lean](../../general/tapped/README.md). Its schedule remains that of an odometer. |
| A count selects a word in a separate array at fixed sites | [Checked in Lean](../../collision/dot/README.md), as is [first-match selection](../../collision/memory/README.md). The array is read in one direction. |
| Any three-state finite automaton drives a continuously monitored detector | [Checked in Lean](../../general/trit_latch/README.md) with an exact 17-tick signal on acceptance. |
| Two independent masks rewrite a whole vector and a third sweep restores the input | [Checked in Lean](../../general/nand_sweeps/README.md). The controls are fixed when the row is prepared. |
| A stored triple computes a nonlinear enable for its second operation | [Checked in Lean](../../general/nand_fuse/README.md). The target is a Toffoli output. A program still needs to use that target. |
| The address and both data bits survive until the next visit | [Checked in Lean](../../general/retained/README.md) at arbitrarily many positions. The first address alternates. |
| A program ends, new records keep appearing, and old lows control new receivers | [Checked in Lean](../../general/reread/README.md). The allocation schedule is fixed. |
| Full-row return with four more digits per scan | [Checked in Lean](../../general/growing_word/README.md). The carry chooses a block, but the edge gate has only one recurring answer. |
| A signal returns to its launch site and reaches a stationary detector | [Checked in Lean](../../general/round_trip/README.md). [Repeating trips](../../general/return_loops/README.md) use a fixed cycle. |
| A bit of a running source controls a fixed permanent alarm | [Checked in Lean](../../general/capture/README.md) with a specified read time. |
| A detector watches a growing word every tick and first reports exactly on a matching digit | [Checked in Lean](../../general/watched/README.md), including a bit that leaves the patch and returns. [Every first hit is before 4 × 123⁸⁷ ticks](../../watch/deadline/README.md). |
| A controller rereads seven cells, chooses a physical branch and returns the computed bit | [Checked in Lean](../../general/sensor_orbit/README.md) with a [two-way branch](../../general/fork_loop/README.md). |
| First changes at unboundedly many locations affect recurring selectors on one orbit | [Checked in Lean](../../general/fresh_storage/README.md). The minimum length of the word tends to infinity. |
| Old triples compute independently while a nonlinear result generates new pairs | [Checked in Lean](../../general/coupled_read/README.md). The new pairs alternate. |
| A NAND result selects both input bits of the next gate | [Checked in Lean](../../general/echo_path/README.md), using [two writes](../../general/echo_archive/README.md). One bit crosses each instruction boundary. |
| Four commands at a moving program boundary and an invertible archive | [Checked in Lean](../../general/packet_diagonal/README.md). The active register has two states. |
| Every step of an arbitrary marked cyclic tag system at externally selected times | [Queue](../../compass_queue/overview/README.md) and [Bell](../../compass_bell/overview/README.md) have a proved invariant on one unedited orbit. |
| The same simulation with an exact halt signal independent of the external schedule | **Missing** |

## What to try next

**Test the signal independently of the reader.** On compact Bell the
four-entry example starts with a single one. A newly generated one fires
the gate at tick 1,671,969. On empty input the gate already pulses at
tick 97. Demand a proof of silence for every nonmarking input. For
Queue, test a [stationary contact](../../compass_queue/station/README.md) with
several unknown bits and a data-dependent arrival time. A [finite
filter](../../compass_queue/filter/README.md) at a single site must remember enough
to handle long shared prefixes. A [two-bit window](../../transit/film/README.md)
on an interior walk fails on two specific programs.

**Let an old record decide what goes into a new one.** The earlier
milestone of rereading the whole first output on a second sweep is now
[proved for two independent XOR masks](../../general/nand_sweeps/README.md). A
[two-selector program](../../general/dual_tape/README.md) uses the same two moving paths
for both writes and sends the new low result to the next address.
The [archive](../../general/reread/README.md) keeps allocating space and reading old records.
Its new symbols alternate predictably.

1. **Choose an old operand.** Start with two independently loaded pairs
   and a selector computed during the run. Deliver only the selected value
   to an active controller. Test every combination, including equal values,
   and vary each stored bit independently. [Retained banks](../../general/retained/README.md)
   and [chained tables](../../collision/bank/README.md) are existing pieces.
2. **Use the value to write a fresh record.** Supply distinct entries
   for zero, one, padding and the marker. Let a computed bit choose what
   to append or whether to append at all. [Nonlinear updates](../../general/nand_fuse/README.md)
   and the [gate on a growing edge](../../general/growing_word/README.md) provide two different
   tests of this interface.
3. **Close the loop.** Require the new record to affect a later decision
   with all older unrelated records preserved. Prove the complete invariant
   at each return. Include both ends of the working word, program phase,
   available material, clock and any copies in flight. The initial patch
   must be independent of the number of repetitions.
4. **Compile an unbounded source.** For the cyclic tag route, verify
   the pass and the exact mark convention in sections 1–3. Alternatives
   include executing a two-counter machine, searching witness tuples
   internally, or finding a universal interpretation of the growing
   diagonal word. Only one complete reduction is needed.
5. **Identify source halting with a physical decision.** For the
   [hexadecimal machine](../../../Rule30/WatchedTable.lean) the equivalence of
   word termination and eventual detection is proved. Its
   [uniform decision procedure](../../../Rule30/WatchBound.lean) rules out
   an effective reduction from universal halting to this test.
   A new layout needs its own detector theorem and
   clock, including silence on every tick before halting.

One [diagonal scan restriction](../../general/diagonal_blocks/README.md) concerns step 3.
With fixed-width symbols and a fixed number of passes, two commands
that act differently on the data must send the next command as a
function of the newly written symbol. Ordinary binary carry and borrow
cannot use that interface. Variable schedules and encodings with
additional state remain possible.

Keep the same initialization throughout each ordinary run. Use one-site
changes and whole-vector replacements only as comparisons. Check the
candidate's causal cones with the native runner before proving its local
rules and the inductive handoff in Lean.


Motion matters. A reader permanently attached to a bounded strip at the
rightmost speed has a finite search bound on periodic tails. A selector
must reach into a growing region or use a slower trajectory. A solution
also needs a fixed alarm that stays silent between all the scheduled reads.
Sections 3 and 4 give the concrete pass criteria.

## 1. Fix the theorem and the source

Fix a universal Turing machine $U$. Write $F$ for Rule 30 on the integer
line. Seek two fixed nonempty periodic tails, an effective encoder $E$
placing a finite patch between them, and a fixed nonempty word $H$.
Choose a space or time word by taking $(a,b)=(0,1)$ or $(1,0)$.
The theorem must hold for **every** input $y$.

$$
U(y) \text{ halts} \quad\Longleftrightarrow\quad
\exists t\ge 0,\ i\in\mathbb Z,\quad
\forall j\in\{0,\ldots,|H|-1\},\quad F^{t+aj}(E(y))_{i+bj}=H_j .
$$

This is [Cook's criterion](https://arxiv.org/pdf/0906.3248#page=1).
Alternatively prescribe $i$ once for all inputs and prove the
equivalence there. Either would make the corresponding reachability
problem computably enumerable complete. For a time word, the tick in
the formula is its first sample. There is no deadline.

[Cook.Marker.correct](../../../Rule30/CookSearch.lean) reduces the spatial
search at any proposed time to a finite computation on periodic tails.
[Cook.pass](../../../Rule30/Cook.lean) and the [fixed detector theorem](../../../Rule30/Plan/Pass.lean)
are conditional reductions. Also exhibit an effective decoder for the
phase and full tape and prove progress on the same run. Decoding can
take variable time. The detector itself must never need the computed
execution history to screen out false positives.

Use [Halava, §2.1, Lemma 1](https://arxiv.org/pdf/2611.29559v2#page=3),
which gives the repaired Neary–Woods cyclic tag construction.
In that construction the clockwise simulator, appendant table and marked
instruction depend on the fixed machine. Only the initial queue varies with
$y$. See also the [companion formalization](https://doi.org/10.5281/zenodo.24778217)
for `EndToEnd.program`, `EndToEnd.halt`, `EndToEnd.seed`,
`RepairedCompilerCorrect.compiler_correct` and `cyclic_seed_queue_primrec`.
We cite this part of the reduction. It is outside the local Lean build.

The source starts in phase zero. Instruction $h$ fires when the phase
**before** a step is $h$ and the head is 1. Even an empty appendant can
fire. An empty queue is silent. Extending the source by a self-loop on an
empty queue preserves this event. The original `CTS.halted` predicate tests
emptiness. Test `Target.marked` on the original table. Alternatively,
[Drain.exhaustion](../../../Rule30/DrainCompiled.lean) proves that `CTS.halted`
on the transformed table is equivalent to the original mark. Its
[Queue application](../../../Rule30/DrainQueue.lean) retains external sensors.

## 2. Reduce to a pass over the original word

Let the program have $p$ appendants $A_0,\ldots,A_{p-1}$. From phase $q$
and tape $b_0\ldots b_{m-1}$, take exactly $m$ steps. Each unread input bit
stays ahead of all newly appended bits. The new phase is $(q+m)\bmod p$ and
the new tape is the following concatenation, in increasing order of $i$.

$$
  \mathop{\Vert}_{0\le i<m,\ b_i=1} A_{(q+i)\bmod p}
$$

Choose $D=\max(2,\max_i |A_i|)$. Each physical slot is a bit or a gap.
Give each old slot exactly $D$ new slots. A 1 writes its appendant followed
by gaps. A 0 writes only gaps. Both advance the phase. A gap writes only
gaps and leaves the phase unchanged. The empty input starts with one gap.

This trades space for alignment. After $j$ passes, $n$ original slots occupy
$nD^j$ slots. Erasing gaps gives the exact logical queue. In
[Pass.lean](../../../Rule30/Plan/Pass.lean), `pass_spec` proves the one-pass identity,
`size` proves the expansion, and `reach_iff` proves equivalence of eventual
firing, including the all-gap case. This part does not depend on Rule 30.

## 3. Find a self-reproducing frame

**Pilot completed with a different encoding.** [Crest](../../compass_bell/crest_pilot/README.md)
now meets the full construction interface for all pilot inputs.
The physical detectors check every tick. The compiler loads
three lists of modular tests and the separate decoder recovers
the source frame from input and elapsed depth. The original
obstructions below still apply to their particular layouts.

**First milestone.** Use the small program `[10, 01, ε]`, mark instruction
2, and take $D=2$. This pilot tests order, phase and reporting. It has no
universality claim. Starting at phase zero gives the following examples.
A dot denotes a gap.

| Input | Padded output | New phase | Mark fires during pass |
| --- | --- | ---: | --- |
| `100` | `10....` | 0 | No |
| `010` | `..01..` | 0 | No |
| `110` | `1001..` | 0 | No |
| `001` | `......` | 0 | Yes |
| `000` | `......` | 0 | No |
| `11` | `1001` | 2 | No, it fires at the start of the next pass |

Concatenating $m$ independently chosen triples `100` or `010` yields
$2^m$ distinct unpadded outputs. A one-bit latch cannot implement this.
For sustained growth use a second program `[1010, ε]`, mark 1, and start
with `10`. Every pass doubles the number of logical `10` pairs without firing.

A stronger [memory and growth test](../../../Rule30/Plan/Growth.lean) uses
`[100010, 010100, ε]` with mark 2. Encode each input 0 as `100` and each
1 as `010`. A pass realizes the Thue–Morse substitution $0\mapsto 01$,
$1\mapsto 10$ and returns to phase zero. Lean proves that on any word of
length $m$, after $j$ passes the logical tape has length $3m2^j$, never
fires and still determines the entire input. This is a source benchmark.
Realizing the same behavior in Rule 30 remains open.

### Renewable feedback on one bit

[Loop.lean](../../../Rule30/Loop.lean) proves a single physical write travels
one site to the right and comes back to the original site, after which a
shifted copy of the same conditions holds. The round takes three ticks.
The initial six ticks select one of two independent bits. Changing the
written cell in a diagnostic copy changes arbitrarily late samples.
The [construction](../../general/loop/README.md) inverts one bit indefinitely. The next step
is to accept fresh data or commands during repeated use.

### A bounded feedback test

The [NAND queue experiment](../../general/feedback/README.md) uses shared templates for all
initial states. In one uninterrupted orbit, a write at one fixed site is
read back at another and affects a later write. Crossed interventions on
separate copies check the dependence. Lengths two and three use single
sites, and length four uses pairs of sites with XOR. Each runs for three
rotations and fails on at least one input immediately afterward.

Each template uses new initial constants for later truth tables. The next
test is to remove that dependence on a prescribed number of steps. Seek
a recoverable state at the next boundary with a reusable update rule.
The stationary feedback test and the moving register currently use
different encodings. Even an indefinitely repeating fixed-length loop
would still leave arbitrary queue growth and phase control open.

### Transport before rewriting

**Positive result.** [WireTiles](../../../Rule30/WireTiles.lean) proves that
every bi-infinite tiling by `A = 00001000111000` and `B = A111111`
satisfies $F^{12}(x)_{i+12}=x_i$ for every site. A single tile at its
translated position has an initial cone consisting of that tile and
24 more sites on the right. The next two tiles always suffice. Lean
checks all eight triples and [iterates the identity](../../../Rule30/Wire.lean)
for unbounded time.

Group two short tiles and one long tile into a 48-cell symbol. The
placements AAB, ABA and BAA denote 0, 1 and blank. From a finite message
$w$, place $w_k$ at $-48k$ and repeat blank in both directions outside
the message. For all $t$, a fixed detector at sites 26 through 34
reports symbol $v$ exactly when $48\mid t$ and the symbol at $t/48$
is $v$, taking out-of-range symbols to be blank. The patterns are
`000000100`, `001111110` and `001110000` respectively. At most two
neighboring blocks are needed to check each phase after removing
twelve-site translations. `Wire.tape` gives the entire remaining
message on the same orbit after any number of reads.

[The SIMD search](../../../native/wire_fast.cpp) tests periodic words in coordinates
moving one cell right per tick. Across lengths 1 through 20, 2,097,150
words were tested for return at tick 12. [The scalar verifier](../../general/counted/wire.py)
groups the returns by the first column and the OR of the first two
columns over one cycle. A pair with the same traces supplies the same
boundary to the tile on its left. There were [120 pairs](../../../results/wire.json)
after discarding commuting words. The chosen pair has a simple six-one
extension, and the block clock is a multiple of twelve. The kernel proof
checks the resulting code independently of the search.

```sh
make wire_fast
python3 -m research wire --search --threads 4
python3 -m research wire 01011010
```

**Limit.** [Wire.bounded](../../../Rule30/WireEncoding.lean) proves that after
the last symbols pass, every fixed observation on this encoding is
48-periodic. A computation must leave the pure transport family.
A concrete next test is a receiver at the right end that reacts
differently to 0 and 1 and preserves the incoming data needed for later
reads. Test arbitrary continuations, since a disturbance can propagate
back into the unread tape.

### Left-moving signals and a NAND gate

Repeat `0111111001001101101000110000` in increasing site order with
phase zero at site 0. Keep this background through site 8, except for
two independent inputs $a$ at 1 and $b$ at 8. The row beyond 8 can be
anything, including all zeros. [Carrier.lean](../../../Rule30/Carrier.lean)
verifies the following outputs for every natural number $n$.

| Tick | Site | Bit |
| --- | --- | --- |
| $4n$ | $1-4n$ | $a$ |
| $4$ | $4$ | $a \land b$ |
| $7+4n$ | $1-4n$ | $\neg(a \land b)$ |

Write $z_j(t)=F^t(x)_{j-t}$. Then
$z_j(t+1)=z_{j-2}(t)\oplus(z_{j-1}(t)\lor z_j(t))$.
Agreement on all sites through $j$ persists in this frame. The
background repeats every four ticks, with $z_0$ always zero. This
preserves the first bit relative to the background. For all four
inputs, the entire half-line through 8 agrees at ticks 9 and 13.
That repeat and the samples at ticks 7 and 11 prove the NAND claim.

To [rediscover it](../../general/carrier/carrier.py), run `python3 -m research carrier`. For each
candidate time period up to four, seed a zero column and try every
nonzero trace immediately to its left. Solve the recurrence for the
preceding column until a pair repeats. On a closed ring, try independent
inputs immediately after two zero columns and look for NAND back at
the first input site. The checker uses packed bits. The tests also
evolve ordinary laboratory coordinates with four different right tails.

This signal may leave a wake on its right, consistent with the
[localized glider theorem](../../../Rule30/Front.lean). The [register](../../general/register/README.md) uses this
carrier to keep the final answer after a chain of NAND gates.

### Programmed finite computation

[Commands.lean](../../../Rule30/Commands.lean) compiles an arbitrary length-$N$
sequence of pairs at coordinates $-1,0$ of the left-moving frame into
a patch of $28N$ cells. A separate register at coordinates 1 through 8
stores two independent operands. For every two-input Boolean operation,
a program of one to eight ticks restores a well-formed register with
the result at coordinate 8. [Register.computer](../../../Rule30/Register.lean)
proves closure for all instruction lists. [Nand.checkpoint](../../../Rule30/Nand.lean)
and [Nand.output](../../../Rule30/Nand.lean) prove successive operand loads,
gate outputs and the final transfer to the carrier.

The register has four states at instruction boundaries and executes
a stream fixed at initialization. The data cannot change any later
pulse, since a left-moving prefix depends only on itself. Even a
repeated instruction list can only give a finite-state trajectory
at these boundaries. An unbounded simulation must do more than
repeat a finite control sequence on these same eight sites. A useful
next test is whether results in the wake drive new storage or control
outside that prefix.

### A scheduled zero test

A [27-cell clock](../../general/zero/README.md) converts an arrival delay into a trit. The
same follow-on program is prepared for either result and can consume it
on the same orbit. A second layout emits a unary countdown. The clock
itself repeats every 384 ticks while the incoming guard holds. An
arbitrary count is represented by the number of remaining periods
before the guard is consumed.

A useful next target is to move the count into writable storage while
the clock runs. The zero trit should then trigger another operation on
that storage. Repeating this step would require a fresh guard and a
way of producing the next schedule from the data. A compiler that
prepares a finite number of tests still needs a bound at initialization.

### A counter and two moving copies

[The counter proof](../../general/counter/README.md) gives an arbitrary number of clock
bits on the left edge of a single-site seed. In order of increasing
coordinate, a shift of $2^i$ ticks flips tap $i$ and preserves the
earlier taps. A suitable phase gives a finite prefix containing any
desired word. The set of these prefixes is closed under time evolution
in the moving frame. At every tick, the left taps and the right edge
block each independently determine the input. Appending a word
preserves the entire earlier prefix.

The [search](../../../native/clock_fast.cpp) found taps at 3, 8, 29, 400 and 87,867.
The [decoders](../../../Rule30/RightDecode.lean) can track what information
survives an interaction behind either edge. A free-running counter
can supply delays, but the simulation still needs data-dependent
control and a fixed detector.

### Screen the backgrounds first

A site permanently equal to 1 forces the next two sites on its right to
settle to `01` within nine ticks. Eight ticks can fail. Starting from an
alternating left tail, choose a 1 just inside that tail. Its entire left
side stays fixed, and the fixed region advances by at least two sites every
nine ticks. For a detector ending at site $r$ and a site $i$ held high
from tick $T$, it suffices to check through

$$
  T + 9\left\lceil\frac{\max(0,r-i)}{2}\right\rceil .
$$

[The Lean proof](../../../Rule30/Plan/Pinned.lean) supplies the bound for both
orientations of an alternating left period and for `Stream.encode`.
For a stationary detector these are decidable searches, so exclude
these left tails for that route. The [moving-front theorem](../../../Rule30/Cascade.lean)
also bounds fixed-depth tests on the indicated moving front.
[Edges.hit_iff](../../../Rule30/Edges.lean) goes further. Even an observer of both
complete outward-moving half-lines with finite internal memory has a
computable search bound when the transitions and alarm are effective.
Slower moving readers inside the expanding interval are outside that bound.

### Which alarms could work?

**Exclude `0`, `1` and `11` for any computable finite-patch encoding.**
Let $i$ be the detector position, $a$ the start of a patch of length $m$,
and $p,q$ the lengths of the two periods. Put

$$
D=|i-a|+m+p+q+2.
$$

[ShortAlarm.bounded](../../../Rule30/Plan/ShortAlarm.lean) proves that for these
three detectors, an occurrence at any time implies one by tick $21D$,
inclusive. The [executable proof](../../../Rule30/Plan/Probe.lean) checks the
finite cone and proves its Boolean result equivalent to eventual firing.
Given a computable encoder, this would decide the source halting problem.
The bound is on simulated ticks. A direct triangular cone calculation
takes quadratic work in $D$. The result leaves the other two-cell words
`00`, `01` and `10` open.

The argument uses three facts about the local rule.

1. An equal adjacent pair at site $j$ forces an equal pair starting
   somewhere from $j+1$ to $j+4$ on the next row. A column high from
   time 0 through $n$ forces an alternating segment of length $n+1$
   ending at that site on the initial row. On a nonalternating left
   period, the supply of equal pairs prevents a high run starting at
   $s$ from lasting through $D+4s$ at the relevant sites.
2. While one site stays low, its right neighbor cannot fall from 1 to 0.
   Two neighboring sites low from tick 0 through $n$ force zeros on the
   entire initial interval of their cones. For a nonzero initial row,
   these facts force a 1 at the requested site by $5D$.
3. Until `11` appears, a high right cell stays high. Apply the first bound
   with $s\le 5D$ to get $D+4s\le 21D$. The all-zero row stays zero.
   The alternating left case follows from the earlier freezing bound.

[Recurrence.returns_iff](../../../Rule30/Plan/Recurrence.lean) gives an unbounded
version for arbitrary rows, including nonperiodic ones. The pattern `11`
returns arbitrarily late at any particular position exactly when there
are equal adjacent cells arbitrarily far to the left initially and the
orbit never becomes globally zero. A nonempty finite seed on blank tails
satisfies both conditions. Its rightmost 1 travels right forever, so it
cannot vanish. Thus even a finite delay before enabling this alarm would
leave infinitely many false reports on any such silent input.

### Test the alarm independently

For the pilot, [Quiet.lean](../../../Rule30/Plan/Quiet.lean) proves that `0`
through `000000`, `1` and `010` never fire. The zero words empty their
queues. The orbit of `1` repeats after six steps, and `010` joins it
after one step. In contrast, `001` reaches the mark after two steps.

If the eight silent orbits collectively visit every pattern of a window,
**no fixed predicate of that window at a single tick** can be the alarm.
Any alarm that reports on `001` must also report on a silent input. This
is the Lean theorem `Quiet.no_alarm`, conditional on coverage. It does
not constrain the clock, tape decoder or evolution outside the window.

[The SIMD search](../../../native/silence.cpp) tests a five-bit header followed by two
distinct $b$-bit input blocks (one per symbol), a six-bit trailer and
a right period. The detector sees only the header. For $1\le b\le 6$,
both period lengths range independently over 3 and 4. This includes
lengths 1 and 2 by repetition. The trailer may be arbitrary, so a
shorter end block can absorb initial cells from the right period.
A shorter header can be extended to the left with the last few sites
of the left period. Rotate the corresponding period when needed.

For each nonalternating left period, simulate one block repeated one
through six times. For each choice of the zero block, intersect its
missing patterns with those of a single copy of each different one
block. This factors the computation over the two blocks. Then
[replay](../../general/silence/silence.py) the remaining pairs and add the word `010`.

```sh
make silence
python3 -m research silence --threads 4
```

The [24 records](../../../results/silence.jsonl) cover 5,767,888,896 assignments,
including nonminimal periods. Through tick 384 inclusive, only 66 pairs
still lacked a pattern after the first seven inputs. All lacked only
`10101`. The input `010` supplied it in every case. Both AVX2 and AVX-512
gave these counts. The search data are experimental. The fields
`after_zero` and `after_zeros` count incomplete single-block assignments
before pairing. Each residual triple gives the index packing the zero
block, trailer, header and both periods in that order from the low bit,
the one block and the mask of missing patterns. Within each field,
the low bit comes first.

Alternating left periods are handled separately. With a fixed patch
start and at least $n$ shared initial sites after $n$ common leading
zeros, `Quiet.indistinguishable` proves that **any fixed window has
identical histories** on some marked and unmarked inputs. Use $3k+2$
leading zeros and a final 1 versus a final 0. Choose $k$ so large that
the difference cannot reach the window before it freezes. The theorem
allows any right period and any window location.

### Rule out the five-cell header in Lean

**Theorem.** [Header.impossible](../../../Rule30/Plan/Header.lean) rules out any
fixed predicate of the five header sites tested at each tick. The input
patch begins at 0 and contains five shared header bits followed by a fixed
block for each symbol and an arbitrary input-dependent suffix. The two
blocks are distinct, both of width $1\le b\le 6$. The left period has
length at most four. There is no bound on the right period. The result
requires correctness on all inputs of the pilot. `Header.no_construction`
applies it directly to `Target.Construction` with the identity seed and
an exact detector anywhere within the five sites.

Use $0^{514}$ and $10^{513}$. Neither ever reaches the mark. Reading
the leading 1 appends `10`, then 513 zeros return the source to the same
phase as after reading `1` alone. For the nonalternating backgrounds,
these two inputs together realize every five-bit pattern at ticks
$0\le t<512$. Even at width one their suffixes lie outside the entire
cone. The alarm would have to fire on at least one of these inputs to
report the mark on `001`. The alternating case uses indistinguishability
instead.

The proof checks the following steps without importing any search records.

1. [Packed](../../../Rule30/Plan/Packed.lean) packs independent orbits into the
   bits of a natural number. It proves that the recorded samples agree
   with Rule 30 and that every reported pattern actually occurs.
2. [PackedInput](../../../Rule30/Plan/PackedInput.lean) constructs each batch.
   First vary the header and zero block. Where patterns are missing,
   fix both and vary the one block. A nonempty mask at the end fails.
3. [PackedSound](../../../Rule30/Plan/PackedSound.lean) proves that a successful
   batch covers every admissible pair of blocks.
4. [PackedCheck](../../../Rule30/Plan/PackedCheck.lean) uses `decide +kernel` on
   all 22 nonalternating period words of lengths three and four at all
   six widths. Periods one and two are covered by repetition. The final
   theorem translates the actual encoder into these batches.

This excludes the alarm even if the rest of the tape can be read
perfectly. It does not address other observation sites, longer periods,
non-block encoders or a compiler restricted to a different source language.

### What the first search rules out

The [pass search](../../general/pass_search/pass_search.py) first checks a necessary condition.
Start every nonempty input with one shared header of $h$ bits, a fixed
$b$-bit block for each 0 or 1, and a fixed end block. Use two fixed periods
counted outwards. At every silent checkpoint read the slots and end at
the same alignment as the input. A single partial lookup table must decode
each block as 0, 1, gap or end. Multiple blocks may give the same answer.
This includes exact words and disjoint masked classes.

For each length $n$, use $T(n)=\tau n+b$ ticks per pass with
$\tau\in\{2b,2b+2\}$. Allow arbitrary history outside the output slots and
end. [Rightmost differences](../../../Rule30/Front.lean) travel one cell right per
tick. Choosing $T(n)=2bn$ instead would put a rightmost difference in the
first input slot directly inside a fixed output end marker.

**Theorem for two-bit slots.** [TwoBit.no_dictionary](../../../Rule30/Plan/TwoBitPilot.lean)
rules out this layout at $b=2$ for both clocks. It allows arbitrary shared
left and right exteriors, including nonperiodic ones. The six inputs
`0`, `1`, `00`, `01`, `10`, `11` suffice. They are silent on their first pass.
For two-bit inputs only the final two output slots and end are needed.
Four distinct symbols exhaust the four possible blocks. [TwoBit.lean](../../../Rule30/Plan/TwoBit.lean)
checks every assignment in Lean's kernel. [Planes.lean](../../../Rule30/Plan/Planes.lean)
represents many light cones at once by two bit masks per cell, one for each
possible value. It proves coverage even when some cells admit both values.

**Bounded evidence for wider slots.** The [AVX sweep](../../../results/passes.jsonl)
covers $h=3,4,5$, $b=2,3,4,5,6$, both clocks and both period lengths
independently from 1 through 4. For each fixed parameter set it counts
$2^{3b+h+\ell+r}$ bit assignments for the 0, 1 and end blocks, header,
left period and right period. This nominal count includes invalid and
repeated encodings. The lookup table is inferred from the observations.
If one block needs two different labels, every such table fails.

| Slot width | Assignments | Last input needed in this order |
| ---: | ---: | --- |
| 2 | 6,451,200 | `00` |
| 3 | 51,609,600 | `10` |
| 4 | 412,876,800 | `11` |
| 5 | 3,303,014,400 | `010` |
| 6 | 26,424,115,200 | `0000` |

Of 30,198,067,200 assignments, 93 survived all nonempty silent inputs of
length at most three. All 93 failed on `0000` during the first pass. The
`counts` array in each record aggregates the 16 period-length combinations
after each input, stopping at zero. Trials run by pass number, length and
lexicographic order, starting with `0`, `1`, `00`, `01`, `10`, `11`, `000`,
`010`, `100`, `110`, `0000`. Marked passes and all later passes on that input
are omitted. The filter imposes no phase, detector or empty-input checks,
so failure already excludes a full solution of this form.

The [separate Z3 experiment](../../../results/exteriors.jsonl) leaves the shared
exterior bits free over the entire cone of the six shortest inputs. The
`exact` mode requires a single block per symbol. The flexible mode permits
multiple blocks per symbol. Four-bit slots can pass these inputs with
longer exteriors. The [regression tests](../../../tests/python/general/test_pass_search.py) include
a layout that then fails on `000` at tick 28 and on the second pass of `0`
at tick 32. The recorded Z3 run timed out on the flexible three-bit case
with $\tau=8$ and the exact four-bit case with $\tau=10$. The following search resolves both cases computationally.

```sh
make pass_fast
python3 -m research pass_search
python3 -m research pass_search --sweep --max-width 6 --threads 4
python3 -m research pass_search --exteriors --timeout 180000
```

### Compress the right exterior

In coordinates $a_i(t)=F^t(x)_{i+t}$, put $d_i(t)=a_i(t)\lor a_{i+1}(t)$.
Then $a_{i-1}(t+1)=a_{i-1}(t)\oplus d_i(t)$. Summarize the first $m$
right exterior cells by $a_i(t)$ for $2t<m$ and $d_i(t)$ for $2t+1<m$.
Prepending one bit needs only this summary. Starting from the empty key,
prepend both bits to every key, merge equal results and add their weights.
A shorter key is simply a truncation. [Boundary.lean](../../../Rule30/Plan/Boundary.lean)
proves these operations preserve coverage and that replacing an exterior
by one with the same key preserves the pass output. It also proves that
a prescribed output uniquely fixes a fresh bit on the left.

[The runner](../../../native/exterior.cpp) uses $T(n)+nb$ right bits for input length $n$.
It tests both one-symbol inputs, then extends each survivor to the four
two-symbol inputs. The cases share the same left and right bits wherever
their cones overlap, relative to the first slot and the end of the input
respectively. Each word must use the same dictionary. The search leaves
all header, alarm and phase behavior unconstrained.

| Width, clock, dictionary | Right bits for two symbols | Distinct keys | One-symbol matches | Two-symbol matches |
| --- | ---: | ---: | ---: | ---: |
| 3, $\tau=8$, flexible | 25 | 8,087 | 134,180,595 | 0 |
| 4, $\tau=10$, exact | 32 | 57,741 | 10,490,002 | 0 |

The [full grid](../../../results/boundary.jsonl) includes $\tau=2b,2b+1,2b+2$.
Each one-symbol count uses the shorter cones and includes multiplicities.
`one_bit_classes` counts survivors after merging right keys, and
`extensions` counts their refinements to longer right keys before extending
the left bits. `nominal` counts all assignments to $3b$ input block bits,
$T(2)$ left bits and $T(2)+2b$ right bits, including coincident blocks.
For four-bit flexible tables, stop at the first success. Each of those
three witnesses fails two separate scalar continuation tests. This leaves
the existence of a different witness passing longer tests open.

```sh
make exterior
python3 -m research boundary_search --threads 4
make replay
```

The optional [AVX-512 replay](../../../tests/native/exterior_replay.cpp) recomputes keys
from representative cones, enumerates every free left bit in parallel
and checks all five count fields for the two rows above. The numerical
results are experiments. No Lean theorem assumes their correctness.

### Read neighboring cells

In the [context sweep](../../../results/context.jsonl), a decoder reads a block
plus $c$ neighbors on **each** side, with $c=1,2$ and $2\le b\le5$.
The other parameters are unchanged. Since $c\le b$, every initial window
on a nonempty binary word appears on a word of length at most three.
The runner includes all those windows before it tests any later output.
Overlapping windows still advance by exactly $b$ cells.

The smaller radius again failed during the first pass. With radius two,
12,688 of the 3,773,952,000 assignments passed all first-pass observations.
Only four survived the first five second-pass observations. All four
failed on `010`. In [one regression case](../../../tests/python/general/test_pass_search.py),
at tick 118 the window `001011111` had to denote a gap but had previously
denoted 0. Reinitializing the exterior at a checkpoint would invalidate
this test.

```sh
python3 -m research pass_search --sweep --context 1 --max-width 5 --threads 4
python3 -m research pass_search --sweep --context 2 --max-width 5 --threads 4
```

### Further checks on a candidate

1. Change the layout before enlarging the decoder search. Try a wider
   detector, a different location or a different input geometry. Screen
   the chosen detector on silent orbits before testing the pass contract.
2. Restore the full contract. Include the empty input as one gap, decode
   the phase, check the detector at **every** tick and require a report on
   marked passes. Replay at least three passes for each survivor from the
   original row. **Never reset the row or paste on fresh tails.** The runner
   already uses cumulative tick counts from tick zero for slot observations.
3. Replay independently in the scalar simulator. Save the first failing
   input, pass, tick, site and conflicting labels. The [earlier search](../../../results/sweep.jsonl)
   on head and halt observations cannot validate a full tape.

[One regression fixture](../../../tests/python/general/test_plan.py) uses phase headers `100,110,101`,
stop `000`, blocks `10,11,01,00` for 0, 1, gap, end, and outward periods
`0100` and `1001`. With $T(n)=4n+2$, it gives the correct visible output
at tick 6 for both one-bit words. Input `10` gives a false alarm at tick 4.

## 4. Prove closure over all lengths

The critical step is to find a relation between **every admitted physical
row** and its decoded frame. It must include the actual rows left by earlier
passes, including their history. [Windows.lean](../../../Rule30/Plan/Windows.lean)
gives one sufficient way to prove this.

Let $W(s,t,i)$ be a set of allowed $r$-bit windows starting at site $i$,
$t$ ticks into the pass for frame $s$. Choose $r$ at least as wide as the
detector. A row represents $s$ if every window belongs to $W(s,0,i)$.

* **Initialize and decode.** Prove that every encoded input represents
  its starting frame. Scan the header and slots up to the first end marker.
  Prove the decoder succeeds on some finite radius and every successful
  radius gives the same correct frame.
* **Propagate.** For each $(r+2)$-bit predecessor word, assume its three
  overlapping $r$-bit windows are allowed at $i-1,i,i+1$. Prove that applying
  Rule 30 gives an allowed window at $i$ on the next tick.
* **Report or repeat.** On a marked pass force the detector by the end of
  the pass. Otherwise exclude it at every tick before the next checkpoint
  and prove $W(s,T(s),i)\subseteq W(\mathrm{advance}(s),0,i)$ for every $i$.

Start with $r=\max(b,\text{header width})$. Describe the windows by
position relative to the frame boundaries and the two light-cone edges,
the source slot, and the phase before that slot. Use the finite prefix
scan to establish phase and mark facts. Split linear index ranges and
residues with Lean's `omega` and check the remaining finite words by
kernel reduction. An unbounded quantifier over input tapes still requires
a proof. If a local implication fails, test whether its predecessor is
reachable. Refine a spurious combination by widening the window or recording
the missing correlation. A reachable failure rejects the code.

## 5. Close the reduction

The pilot now composes using the bound of three generations.
Remove this bound while generalizing the phase and output tables. Either
prove the construction for all finite programs or instantiate it for the
one fixed repaired universal program. The pilot alone cannot suffice.
If the spatial layout fails, keep the pass theorem and try a different
representation or variable clock directly against `Target.Construction`.
Failure of one family has no implication for general nonuniversality.

For an absolute alarm a concrete `Target.Construction` gives checkpoints
and a marked-event equivalence. For a freely located word one can instead
instantiate [Cook.pass](../../../Rule30/Cook.lean). A direct proof using
[Queue.marked](../../../Rule30/CompassQueueMarked.lean) could also identify
an exact local event equivalent to the observer’s report for all inputs.
Compose the result with the external source theorem. Exhibit effective
algorithms for the input map, encoder, readout and clock. Arbitrary Lean
function fields alone do not guarantee computability. The encoder must
never need the outcome of the computation.

Run `make check` from the repository root. Audit the concrete theorem for
unproved premises and extra axioms. The current build checks the conditional
bridge and exclusions. It contains **no universal Rule 30 instance**.
