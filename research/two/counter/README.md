# The two-counter route to Rule 30 universality

[The source](../../../Rule30/TwoMachine.lean) has a finite instruction pointer
and two independent natural numbers. An instruction increments a
register and jumps, tests a register and decrements it on the
nonzero exit, or halts. The zero exit preserves both registers.

The goal is a single effective binary input encoder between fixed
periodic tails and a fixed finite halt detector. Once installed the
row evolves under Rule 30 alone. In the [simulation
contract](../../../Rule30/Simulation.lean), every continuing source step takes
a positive number of ticks and every intervening tick must be silent.
A halting source state may incur a finite reporting delay.

[Try both live controls](https://rule30.computer/#circuits?demo=counters&mode=joint&x=3&y=0&t=10),
[program two trits](https://rule30.computer/#circuits?demo=counters&mode=nine&x=2&y=0&t=1157),
[try the earlier detector](https://rule30.computer/#circuits?demo=counters&mode=early&x=13&y=0&t=7),
[run all three transfer loops](https://rule30.computer/#circuits?demo=counters&mode=return&x=4&y=1&t=768),
[read the missing high](https://rule30.computer/#circuits?demo=counters&mode=beat&x=0&y=2&t=512),
[reverse the second write](https://rule30.computer/#circuits?demo=counters&mode=fold&x=3&y=9&edit=w1&t=713),
[read back a binary input at the same site](https://rule30.computer/#circuits?demo=counters&mode=fixed&x=3&y=1&t=585),
or [browse the checked results](https://rule30.computer/#proof?route=counters).

## Two small registers on a common clock

[Four literal input cells](../nine_port/README.md) set X and Y independently
in {0,1,2}. A moving [nine-state packet](../nine/README.md) then executes
[thirteen instructions](../nine_pair/README.md) on either register every
559 ticks, including conditional transfer and addition with carry.
Any map on all nine pairs takes 5,031 ticks. Every eventually
repeating program has a finite encoding independent of its execution.
Both registers remain bounded, and the program specifies the sequence
of instructions in advance.

An [eight-level register](../../../Rule30/TwoFeedbackOctGate.lean) has a
separate live gate. At tick 104 a zero test can change the most
significant stored bit. The return proof covers both settings of
the gate on all ten legal cases.

[All 512 final tests](../nine_alarm/README.md) can use the same stationary
alarm. After a finite program, the first 011101 at site 8 reports that
the resulting pair belongs to the selected subset. Every rejected
input stays silent forever. A [six-turn receiver](../nine_debit/README.md)
returns a live borrow to the packet after an arbitrary-width subtraction.
The bits of each bank are consumed once. A direct ninth-label
extension of the stationary Holly patch [loses information](../nine_holly/README.md).

## Two inputs and a physical branch

[One 32-label table](../../double_relay/frame_pair/README.md) takes every pair
of ordinary natural inputs. A mode from X meets two Y bits in a
single remainder operation. The stationary halt condition is
(X mod 2) XOR the parity of the ones in Y. On the same rows,
[a 40-label table](../../double_relay/slope/README.md) lets the mode enable a
second INCY and two extra DECY instructions. A single sign change
can alter the size of each of arbitrarily many later transfers.
[One sample per tick](../../double_relay/serial/README.md) recovers both instruction
streams from a single trajectory. A separate [19-label program](../../double_relay/skip/README.md)
selects division by two or four. One sign edit can reverse arbitrarily
many later choices and the stationary detector.

[The ternary program](../../compass_growth/counter_race_grid/README.md) gives
a separate nonregular comparison on independent grids. A reader
follows repeated division on a single incoming wave. The detector
compares arrival times chosen by the encoder. It does not receive
the final remainder directly. A [single changed debit](../../compass_growth/counter_race_gate/README.md)
after arbitrarily many passes redirects the rest of the computation
to the continuation of a legal accepting run. On the
[split installation](../../compass_growth/counter_race_impulse/README.md), one
generated high at the first Y test supplies the entire later wave.
Deleting it removes every later endpoint on the original path.

[A two-register interface](../../double_tape/probe_duo/README.md) supports
arbitrary instruction tables on one unedited orbit. An external
controller chooses the sampling dates and tracks the instruction
label. A [single moving head](../../double_tape/probe_sweep/README.md) also suffices
for this external protocol. A [slower head](../../double_tape/probe_beam/README.md)
can also stay at one physical cell or move east one site per tick.
Closing this control loop within Rule 30 remains open.

[Multiplication and division by three](../../double_tape_pent/prime/README.md)
reuse each newly computed quotient digit on a live return.
[A fixed three-site station](../../double_tape_pent/radix/README.md) receives both
the previous quotient digit and the carry on every pass. One station
bit tests divisibility by three for each prefix.
A separate [one-site detector](../../double_tape_pent/beat/README.md) reads
eleven samples at site −535 to recognize marked zeros in an
arbitrary mixed stream of literal operations.

## Reading and changing the live registers

[Four sites](../../double_relay/pulse/README.md) identify the next digit at its
first opening, including the final key. Counting eleven such events
between [instruction headers](../../double_relay/frame/README.md) recovers the
Fold trace for X = 0 and every natural Y without a supplied clock
period. The timing survives a change to the live sign.
[A serial reader](../../double_relay/serial/README.md) obtains the whole trace
with exactly one physical measurement at every tick, including the
altered gate after a live edit.

[A full adder](../../double_tape/remote_adder/README.md) takes independent X and Y
bits and exposes the sum on the Y ray. Changing the sum changes
the outgoing carry in all eight cases. A [three-bit register](../../double_tape/probe_drive/README.md)
can instead run indefinitely with a one-site direction control.
[Variable-length control](../../double_tape_pent/tempo/README.md) supplies 205
disjoint stationary reports for the five-state machine.
[Varying the gaps](../../double_tape_pent/front/README.md) implements any map on
five states in 41,126 ticks. The [direction switch](../../double_tape/probe_mirror/README.md)
extends signed arithmetic to growing widths with external sampling
and at most one changed cell per operation.

[Repeated division by three](../../compass_growth/counter_race_rebound/README.md)
uses a single incoming wave. Each pass encounters the wave again.
No quotient digits or list of pass lengths are encoded. For X = 0
these inputs all halt, with Y controlling the number of passes.

[Two adder outputs](../../double_tape_pent/saved/README.md) become the next
pair of live operands every 8,245 ticks. In a separate
[arbitrary-width circuit](../../double_tape_pent/serial_add/README.md), the
physical bits of X + 1 feed a second adder. The resulting carry
tests X ≥ Y using complemented Y. [Packing twelve literals](../../double_tape_pent/parcel/README.md)
per full pass speeds up bounded queries. An unbounded query stream
still requires an infinite input program.

[Five cells or six samples at one site](../../double_tape/remote_beat/README.md)
replace the 64-cell receiver on the same finite rewrite inputs.
The first small reports precede the original one by 40 and 31 ticks,
respectively. Both sizes are minimal for their specified windows.

## Two independent input halves and one fixed detector

[One twenty-label program](../../compass_growth/counter_race/README.md) reads
X from the negative half of the input and Y from the nonnegative
half. Its first 0011 occurs at tick 286Y+26 if Y ≤ X. Otherwise
it enters an infinite transfer loop with Y−X, staying silent.
The split and the comparisons hold for arbitrary natural operands.
[A sequence of refills](../../compass_growth/counter_race_series/README.md) can
reuse the unspent Y across any finite list of comparisons.
[A computed selector](../../compass_growth/counter_race_select/README.md) releases
the pulse only if an input bit agrees with the parity of Y.
[A second physical decision](../../compass_growth/counter_race_dual/README.md)
can then drain X and test it at the same fixed detector. Two separate
one-site interventions select between two hit dates and silence.
[Simultaneous arrivals](../../compass_growth/counter_race_cancel/README.md)
can instead cancel. The detector then fires exactly on inequality.
[A surviving equality marker](../../compass_growth/counter_race_feedback/README.md)
can receive a separate signal from Y. Their joint contact either
reports halting or restores the marker and starts unbounded transfers.
[Repeated division by thirteen](../../compass_growth/counter_race_division/README.md)
allows arbitrarily many refills and visits to this same marker.
The four-cell detector accepts when a selected digit appears. The
encoder supplies overlapping prefixes of the initial operand.
[A finite reader](../../compass_growth/counter_race_reader/README.md) follows every
instruction before the verdict from four stationary sites. The reader
keeps only a label and a countdown.
[Reading the quotient from earlier writes](../../compass_growth/counter_race_store/README.md)
removes every X-zero probe while preserving the stationary alarm.
This version searches a finite suffix of unbounded length.
[Two legitimate inputs](../../compass_growth/counter_race_interlock/README.md)
can differ in an eleven-site interval and change an arbitrarily late
DEC Y, a following write, and the first stationary alarm.
[A running sum of base-13 digits](../../compass_growth/counter_race_sum/README.md)
uses the last X debit of each pass to select addition or subtraction
on Y. The number of direction changes before the verdict is unbounded.
The encoder supplies the successive Y prefixes.
[A reader with four fixed taps](../../compass_growth/counter_race_chase/README.md)
tracks the instructions one tick at a time. Two moving positions
serve as external memory. The observer never changes the row.
[One moving read head](../../compass_growth/counter_race_solo/README.md)
can replace these two positions by sampling the Y-zero ray on its
outward trip. Its distance still acts as external memory.
[A bit under the moving head](../../compass_growth/counter_race_shorten/README.md)
can shorten an arbitrarily long X transfer and change the subsequent
instruction from INC Y to DEC Y. The edited trace is a reader test.

[A late debit on a second transfer](../../compass_growth/counter_race_relay/README.md)
selects between a stationary report and a run in which the total
grows by one at every pass.

[Reusing the original Y wave](../../compass_growth/counter_race_bridge/README.md)
reads every unit of Y−X for X ≤ Y. One read head and two external
pebbles follow this transfer and the subsequent growth.
[One reader and a blind walker](../../compass_growth/counter_race_march/README.md)
handle all input orders without pebbles. On Y > X the total doubles
on successive passes. A one-site edit at any return changes silence
to a first report sixteen ticks later. The walker is still external.
[One inertial frame](../../compass_growth/counter_race_stride/README.md) replaces
the walker with a fixed line and a single reader position. Site 7
detects either the original stop or an injected extra Y, with no
external timing required at the detector.

## Unbounded halting at a fixed site

[The stationary construction](../column_machine/README.md) proves
`Two.Realizes` for every table with a single eleven-site word checked
on every tick. Each input cell is computable and the row has fixed
periodic tails. A boundary of even one such row would decide halting
for its entire size class. An effective finite encoder remains open
in general. [For all two-label tables](../column_twin/README.md), the exact
shared cutoff is known and the patch has 156B+313 sites at operand
capacity B ≥ 2. [For all three-label tables](../column_route/README.md),
the shared cutoff is exactly 3B stages. One table transmits both
starting counters in the single detector date.
[For all four-label tables](../column_height/README.md), 40B stages
suffice. For any label count an effective bound on the smaller
counter throughout first-halt paths would make halting decidable.
[Five labels](../column_blind/README.md) admit a quadratic cutoff. An
exceptionally late first halt would require six distinct labels.
[At six labels](../column_transfer/README.md) a quadratic bound is both
sufficient and necessary. [A smaller installer](../column_sheet/README.md)
can leave individual instructions programmable. It also handles
arbitrary table sizes with one usable increment per register.
[A rank certificate](../column_regions/README.md) now permits any number of
strongly connected components of up to five running labels each.
The automatic checker proves whether any ranking meeting these
conditions exists, including for larger components.

## Unbounded halting on a moving ray

[One twelve-site pattern](../../two_reach/sparse/README.md) gives exactly one
halt pulse on a row with fixed periodic exteriors. With M labels the
physical delay is at most 65 ticks per source step plus a constant
depending only on M. Any individual input cell can be computed, but
the proof supplies no algorithm for finding the end of the finite
patch. The word moves left six sites per thirteen ticks. The
[permutation construction](../../two_reach/dwell/README.md) makes the radius
obstruction explicit and uses one query schedule across table sizes.

[One raw bit checked every 26 ticks](../../two_reach/stream/README.md) suffices for
any two-counter machine and any input. On a single prepared orbit, the
bit at site `2 − 12k` at tick `26k` is initially low, goes high iff
the machine halts and then stays high at all later checks. A
[ten-site word](../../two_reach/stream/README.md#a-ten-site-pattern-on-every-tick)
also detects halting on every ordinary tick along this line, without
a clock filter. The [permutation version](../../two_reach/first/README.md) also makes the entire input
query schedule uniform across table sizes. Both use a computable
left tape of unbounded extent and a moving readout. Neither satisfies the
finite encoder and fixed detector contract above.

[A race between two programs](../../two_reach/race/README.md) detects the earlier
first halt or an exact tie on one orbit. An effective cutoff for one
program suffices to decide whether it wins or ties an arbitrary rival.

## Bounded halting for arbitrary programs

[The five-state compiler](../barrington/README.md) gives a fixed detector
for every program, both inputs and any chosen horizon H. It covers
every tick, including the whole future after the decision. One initial
cell selects the complementary question. The [compatible path verifier](../../two_reach/pool/README.md) has a quadratic
bound in H at a fixed label count. Its [26-tick version](../five_maps/README.md)
tests one literal per pair of commands and retains any success at a
single raw site of the moving packet. The installed row still depends
on H. [A recurring detector](../../double_tape/beacon/README.md) reissues a
positive answer every 91,639 ticks and is silent on all other ticks.
[A sensor](../../double_tape/sensor/README.md) can sample eight cells from the
running orbit before each later signal and retire a positive answer.

[Disjoint midpoint programs](../../two_reach/overview/README.md) exploit deterministic
execution. On a two-label, two-step example they reduce the command
count from 27,801,648,795 to 11,341. [Sparse command sites](../../two_feedback/serial/README.md)
also allow one orbit to answer every horizon for any input. The latter
requires an infinite input-dependent left tape and a moving sampler.

[An addressed branch](../../two_reach/register/README.md) carries a two-bit program
counter between rounds and uses it to select among four physical tests.
[Periodic device programs](../five_device_period/README.md) now have a
computable western period and patch bound. The construction recovers
the input from a repeating command stream, independently of all five
possible packet states. It still requires that repeating schedule.

[The final two instructions](../../two_reach/finish/README.md) can run on the
actual threshold flags. Editing one of them can change either the
stationary halt signal or the arrival time at a further arithmetic
program, depending on the selected ending.

[Two independent marks](../../two_reach/marker/README.md) implement first-zero and
last-zero comparisons. In a continuing sequence the previous reply
selects which comparison to perform on the next pair. The start of
each job is fixed by its supplied width.

[Joint zero after independent reloads](../renewal/README.md) realizes
an ordinary program with an arbitrary number of increments per
reload. Undoing either input at the first collision delays its
moving pulse by one least common multiple of the two periods.
[A compressed comparison](../renew_compare/README.md) handles arbitrary
initial values with q residue comparisons, where q is the second
period. The number of physical turns is independent of the first
period. An alternative stationary detector reports existence of a match.
[The comparison result](../renew_sign/README.md) can select INC Y or DEC Y,
followed by a test of the updated Y and a signed change to X. Each
new high bit has a physical use two ticks after it was written.
[A single Y bit](../renew_chain/README.md) can reverse both the X
operation and the stationary alarm at the end of this chain.
[One literal per binary place](../renew_binary/README.md) now suffices
for both directions of both register operations. Flipping an operand
bit at the read changes the result without changing subsequent commands.
[An infinite pipeline](../renew_pipeline/README.md) lets each new result
choose a sign for the next fresh operand. One edited write can change
every later choice on the same ultimately periodic tape.

## Repeating register operations at a stationary controller

[A four-state station](../../double_tape/quad/README.md) releases any of four
different packets into a five-state device and recovers a new
state at the same three fixed sites. With no payload all 256 maps
take 3330 ticks each. A payload adds 73 ticks per turn, and the
same row can handle arbitrarily many passes of different lengths.
The operation stream is supplied separately from the live state.
[A fixed terminal detector](../../double_tape/quad_report/README.md) checks every
tick on programs of arbitrary length with up to 81 commands per pass.
[Repeated tests](../../double_tape/quad_watch/README.md) can instead mark an input
state at each of an infinite sequence of four-state table transitions.

[Three debits per literal](../../double_tape/quad_arithmetic/README.md) can
request min(X,3) debits from Y, with both inputs supplied as
arbitrarily many bytes. [A test at every byte](../../double_tape/quad_gate/README.md)
also gives the complete stream of reports. For X = 2 and Y = 1
one changed X write can suppress all subsequent reports, even
when the chosen digit is in a higher padding byte.
[Read the result during the byte](../../double_tape/quad_flash/README.md)
with a fixed word at site −5335. All four possible labels can be
observed without changing the arithmetic or lengthening a pass.

[A fifth state](../../double_tape_pent/overview/README.md) allows all five packet values
to survive a return. All 3125 maps on five values fit one pass.
The [same terminal detector](../../double_tape_pent/report/README.md) watches
any finite list of devices with up to 47 payload commands per pass.
One literal cell at tick 533 can change the terminal state.
[A bounded halting test](../../double_tape_pent/circuit/README.md) for arbitrary
two-counter tables sends every query to that same physical pin.
Extending the tests to unbounded time still requires a supplied
infinite sequence of queries.
[A recurring five-state alarm](../../double_tape_pent/watch/README.md) uses one
6568-cell pattern to report all positive stages, with no off-phase
matches. A stream supplied on one physical pin gives the same events.
[Four successive debits](../../double_tape_pent/arithmetic/README.md) on each
binary digit pass the live value min(X,4) to Y. A single changed
write high in X can change the amount subtracted and the final alarm.
[A returned bit and a distant input](../../double_tape_pent/rewrite/README.md)
meet and write the next physical command. One change can propagate
through every subsequent write even as the distances grow.
[The same final alarm](../../double_tape_pent/rewrite_report/README.md) applies
to rewrites with gaps of at least 142 and passes of at most 9292
ticks. Reversing a freshly written command preserves the schedule.
[Read every returning control bit](../../double_tape_pent/rewrite_watch/README.md)
by selecting the detector size for a bound on the passes.
[A live X result](../../double_tape_pent/debit/README.md) writes the next Y
command, and changing one actual X digit can reverse the report.
[A periodic borrow test](../../double_tape_pent/carry/README.md) retains the
effect of an intervention indefinitely through zero blocks.
[Five-state readout within the pass](../../double_tape_pent/flash/README.md)
observes any label before the packet returns.

[A fixed 64-cell detector](../../double_tape/remote/README.md) now handles the
final answer for **every finite list of rewrites**, without a gap
or width bound. Only the total duration sets the distance to the
receiver. It also works after reversing the Y command. The sequence
and its duration must still be supplied.

[A two-label controller per phase](../../double_tape/three_schedule/README.md)
accepts any nonempty repeating sequence of INC X, INC Y, DECJZ X
and DECJZ Y. Each label and each exit can select either next label
or halt. Arbitrary natural inputs have a proved finite bound even
when a register grows forever. The operation order is fixed and
the encoder supplies its two independent flag streams.

[Finite trit programs](../../double_tape/three_end/README.md) cost 4239 sites
plus 33128 per instruction on common period-101 and blank tails.
After their last state report they stay silent for the entire future.
[A live subtraction](../../double_tape/trit/README.md) can supply an enable bit
to rotate, swap or retain the initial label. [An arithmetic return](../../double_tape/three_cycle/README.md)
can also carry the label into a fresh subtraction and return a function
of its written digit and wrap to the same stationary sites.
[A fixed detector across bounded-duration arithmetic](../../double_tape/three_signal/README.md)
checks every tick, including the intervals spent away from the station.

[Paired instructions](../../double_tape/three_pair/README.md) allow the live label
to choose X first or Y first. Three physical maps implement all 6561
dispatch tables using independent copies of the two flags. A change
to site −2 can select the other order and change halting. Each completed
pair still updates each register once.
[A shorter dispatch](../../double_tape/three_short/README.md) implements every
one of these tables with nine single-flag commands and a two-key
marker. It keeps the detector and takes 4,444 ticks.

[A finite certificate](../affine/README.md) allows the two labels to select
different arithmetic. In a 13-label program, one chooses INC Y and
the other DEC Y from the same amounts. The next instruction can
distinguish their results. Checking the nine pairs in {0,1,2}² per
phase and live label proves the simulation for every natural input.
The two underlying banks still follow a fixed schedule. For given
register formulas and bank updates, [a finite search](../affine/README.md#inferring-the-dispatch-and-the-largest-guard)
infers the dispatch and all possible valid starting cases.
[A program search](../affine/README.md#finding-the-layout-from-the-program)
can also choose the formulas and updates and export a Lean proof.
[Precisely the multiples of six](../affine/README.md#exactly-which-periods-work)
work as periods for this example, even with arbitrary input recoding.
[The shorter simulation](../../../Rule30/TwoAffineBriefTime.lean) is available
for all certified layouts. Use `two_affine_find.py --short --lean`.

[A recurring probe](../../double_tape/probe/README.md) samples a fresh eastern
cell every 404 ticks and returns that bit to site 7. One fixed
lower tape works indefinitely. Two input cells at sites 10 and 211
can jointly determine a later alarm on this orbit.
[Paired subtractions](../../double_tape/probe_machine/README.md) take this
sample as their actual enable. A joint borrow inhibits the next
sample. Each pass receives a fresh pair of operands.
[A return flag](../../double_tape/three_report/README.md) can also enable stationary
reporting just at selected boundaries, leaving the trit unchanged.
[A single remote marker](../../double_tape/probe_distance/README.md) stores a
natural counter. It moves closer by 58,176 sites every 64,640 ticks
in the moving frame. [One finite program](../../double_tape/probe_autonomous/README.md)
can run at every observation through zero. Its return time is exponential
in the fixed command width, and the readout moves.
[A retained three-bit register](../../double_tape/probe_wheel/README.md)
now uses the very same returns. A mode bit selects subtraction of
one or addition of three modulo eight. A low write can change the
physical carry and the next high bit.
[Higher digits on the same orbit](../../double_tape/probe_counter/README.md)
give the increasing residue at any requested precision while a
second register measures the distance left to the marker.
[A three-cell register](../../double_tape/probe_logic/README.md) retains an actual
nonlinear gate result for 517,099 ticks. The same written bit drives
a stationary detector.
[At a chosen opening](../../double_tape/probe_observed/README.md) the same write
also controls a fixed detector. Its lower tape is independent of the
initial count once that opening is chosen.
[Two distances on the same row](../../double_tape/probe_twin/README.md) implement
(A,N) → (A+1,N−1) for arbitrary A and positive N. Three taps write
before each return and hold at zero. The proof stops at exhaustion.
[A marker-free supply](../../double_tape/probe_supply/README.md) runs indefinitely
from one 17-cell patch. A continuous reading on the k-th carry ray
stays constant through its test window exactly when the low k bits
of the opening number are zero. The width selects the ray and the
window length.

[A label-preserving binary debit](../../double_tape/three_borrow/README.md)
retains the live label alongside the borrow through arbitrarily
many digits and returns to the same trit station. In a two-command
program, toggling one freshly written bit of X can change the
amount written on Y without touching its input.
[An interleaved scan](../../double_tape/three_pick/README.md) lets the label
choose which operand to decrement. The other is copied intact.
A single earlier bit can swap both decisions on the next pair.
[Two consecutive debits](../../double_tape/three_tandem/README.md) use a single
copy of an arbitrary-width operand. The first written digit feeds
the second subtraction one tick later. One initial bit chooses a
stationary test for zero or one.
[A second bank](../../double_tape/three_transfer/README.md) receives the number
of successful X decrements directly as its Y request. A stationary
word now tests whether Y covers min(X, 2).

## Arithmetic and feedback on one orbit

* [Two instructions per round](../../two_reach/pair/README.md) carry the actual
  low bits of both counters through every round for arbitrary tables.
  The label and high-part tests still use an unbounded input stream.
  [Two threshold flags](../../two_reach/high/README.md) can instead represent
  X ≥ T and Y ≥ T. A six-label example needs only three enabled
  commands on a fixed periodic exterior.
* [A transfer with independent inputs](../../double_relay/contact/README.md) lets
  the X test control a reloading Y adder. A fixed six-site detector
  reports at 512X+2. The terminal registers are 0 and X+Y.
* [A five-label comparison](../../double_relay/balance/README.md) reuses both low
  digits in repeated subtraction. The fixed word 00101 reports X ≠ Y.
  Editing either just-written digit can break the silence on equal inputs.
* [Independent register heads](../../double_relay/split/README.md) give the physical
  X and Y zero flags at sites 20 and 19. Strict comparison, XOR and OR
  follow in two ticks. A fixed five-site alarm accepts exactly X < Y.
  [A second loop](../../double_relay/drift/README.md) uses the remaining X units
  to write ⌈(X−Y)/2⌉ into Y on the silent arm.
  [A third loop](../../double_relay/study_return/README.md) drains this amount.
  A one-site edit can redistribute live units and change the third
  loop length while leaving the final alarm date unchanged.
* [Three transfers at fixed sites](../quick/README.md) use the initial
  Y test to choose one or three credits per X debit. They return
  the amount to X and compute parity. One stationary column reports
  both the halting answer and the negative answer.
  [Three samples on one site](../quick_sparse/README.md) suffice.
  Two cannot work even with an adaptive second probe.
* [One register controls the rate](../five_rate/README.md) of transfer
  from X to Y. An edit to the initial Y test produces two Y amounts
  differing by X, which disagree on exactly X later physical tests.
* [A live program counter](../../double_relay/watch/README.md) alternates between
  two DECJZ Y instructions at one tick per debit. The stationary
  detector fires exactly when Y is even and X is zero.
  [A one-column version](../../double_relay/watch_column/README.md) watches site
  2 continuously for two successive zeros. Three adjacent zeros on
  one row at sites 1–3 also identify the first report.
  [A missing high](../../double_relay/watch_beat/README.md) identifies the
  exact starting counters. All nonhalting inputs have the same
  infinite trace on that column.
* [Feeding a sign back to Y](../../double_relay/wire/README.md) on every X debit
  changes the next Y test for arbitrarily many returns. The initial
  registers are arbitrary and Y takes values zero or one on return.
* [Repeated X and Y exchanges](../../double_relay/fold/README.md) feed a sign
  from each pass back into the next Y count. On unary Y with X zero
  the detector recognizes odd binary digit sum, a set with no
  eventual period. The input still supplies the upper block lengths.
  [A fixed-width installation](../../double_relay/fixed/README.md) gives each
  upper digit a raw input slot, including leading zeros. The field
  split and the waits still encode information about the inputs.
  [An online instruction reader](../../double_relay/blocks/README.md) uses only
  three flags and one bit per slot, with a clock set by the binary
  width. It handles all Y with X starting at zero.
* [A conditional X credit](../../two_feedback/coupled/README.md) follows two tests
  at the same moving site six ticks apart. Changing the credit can
  propagate across arbitrarily many launches to the last X-zero test.
* [A repeating conditional loop](../../double_relay/joint/README.md) reuses both
  written digits on the next command. It accepts X in {0,1} and any
  natural Y. A one-cell change at either write can persist forever.
* [A five-way arithmetic return](../five_pass/README.md) brings the leading
  digit and final borrow back to the same eight sites. A fresh
  selector there controls the following subtraction.
* [A nine-tick reader](../five_written/README.md) takes a threshold bit
  directly from a digit just written. Changing that site changes the
  next subtraction even though both final borrow bits stay zero.
* [Two one-site inputs](../../double_tape/stride/README.md) on period-101 stock
  compute a NAND after 1010n+6 ticks. A longer pulse can also send a
  westward response over an arbitrarily long interval.
* [A signed binary register](../../double_relay/signed/README.md) receives an
  increment, hold or decrement from the actual X result. Its digits
  use the same ten cells for all three operations.
  [Two restorations](../../double_relay/restore/README.md) let one X register
  survive two DECJZ tests before selecting one of two Y operations.
  [Repeated tests](../../double_relay/orbit/README.md) reach arbitrarily distant
  digits in a growing phase register.
  [A 14-tick switch](../five_toffoli/README.md) also lets a physical
  borrow control the following operand on a stationary loop.
* [A variable delay](../five_resume/README.md) can return to a common
  continuation after either branch. Timing alignment can make the
  required preparation very large.
  [A second conditional write](../five_carry/README.md) uses the elapsed
  interval and two data cells while preserving the borrow.
* [Two full debits](../../double_relay/twice/README.md) act on the same arbitrary-width
  binary register. Their borrows authorize further debits of Y.
* [The carry from a write](../../double_tape/dispatch_loop/README.md) operates the
  next guarded digit indefinitely. [Both recurring carry copies](../../double_tape/dispatch_ring/README.md)
  can be sampled at site zero. [A two-program race](../../two_reach/race_feedback/README.md)
  can also control repeated arithmetic on the same orbit.
  [A live timer](../../two_reach/race_timing/README.md) changes the delay and
  [three bank writes](../../two_reach/race_relay/README.md) at successive returns.
* [A physical borrow](../five_velocity/README.md) selects whether a spatial
  counter grows. [Its magnitude](../five_arrival/README.md) can determine
  how many countdowns precede the next signed write.
* [Two writes to a single digit](../../double_relay/reuse/README.md) feed the second
  result into a subtraction and the next round. One independent bit
  persists across arbitrarily many rounds.
* [A recurring borrow](../five_rearm/README.md) starts the next geometric
  countdown on one periodic-tail input. [A written binary digit](../../double_relay/guard/README.md)
  also drives a second bank and returns to the packet. These loops
  carry one bit between fresh banks.
* [A live joint zero](../five_joint/README.md) conditionally decrements
  an arbitrary-width base-four register from a geometric marker.
  The resulting borrow reaches a stationary detector.
* [A mutable low digit](../../double_relay/radix/README.md) steers the next
  transfer and changes the later counter values. A single initial
  cell can change the final outcome.
* [An infinite growth phase](../../compass_growth/counter_joint/README.md)
  repeatedly triples the balance. Its unedited continuation stays
  silent. One physical selector controls release at arbitrarily
  late returns under intervention.
* [A conditional wave](../../double_tape/wave/README.md) carries the joint zero
  into infinitely many moving rays. The first tagged answer is
  readable at one stationary site.
* [A controller with an eastern archive](../../two_reach/east/README.md) puts
  arbitrary payload bits on an unbounded family of rays while an
  independent program still controls the stationary detector.
* [Interleaved commands and data](../../two_reach/duplex/README.md) let the
  moving packet test a live answer while a stationary time column
  retains information about both streams.
* [A self-delimiting channel](../../two_six/valve_loader/README.md) supplies
  the program and initial counters from a stationary site while
  [online tap discovery](../../two_six/valve_scout/README.md) locates the readout.
  [Unit-speed probes](../../two_six/valve_track/README.md) now suffice to read
  every step. [Counting occurrences](../../two_six/valve_learn/README.md) takes
  linear memory in the protected width.
  [The exact memory requirement](../../two_six/valve_learn_optimal/README.md)
  and [a nearest-neighbor clock](../../two_six/valve_parallel/README.md)
  cover arbitrary incoming bitstreams. The reader remains external.

## A smaller physical target

[One growing distance](../expand/README.md) can carry both counters.
A nearest-neighbor reference automaton has one stationary controller,
one mirror and one pulse. Three possible return speeds suffice for
arbitrary two-counter tables. The input has two occupied sites.
[Programmed Rule 30 routes](../expand_flight/README.md) now transport
one bit at all three required rates.
[A stationary Rule 30 detector](../expand_signal/README.md) fires once at
the exact delay of any one expanding operation. Periodic command strips
compute both divisibility tests. An autonomous return to a new strip
of the updated length remains open.
[One pulse for a full instruction](../expand_signal_record/README.md)
identifies the next label, both registers and the exponent of five.
A live exit bit returns at a common time for both branches.
[A second stationary word](../expand_signal_halt/README.md) uses that bit
to report whether the next label halts. The two words are checked on
one orbit for all time. Where exactly one exit halts, a one-cell
edit changes the data date and reverses the halt signal.

[Four arithmetic instructions suffice](../quotient/README.md). Encoding the
two counters in the exponents of 2 and 3 gives a single positive
magnitude with multiplication and exact division by either prime.
A failed division keeps the number and takes a different exit.
A stationary implementation would transfer to ordinary two-counter
machines with all intervening detector checks preserved.

[A single base-six scan](../../two_six/overview/README.md) suffices for each instruction.
Two adjacent digits determine each updated digit once the mode is
known. A finite transducer puts each new label on the diagonal.
[On the stored DECY loop](../../two_six/valve_native/README.md), a raw cell three
ticks after loading selects the first command and affects a later
joint-zero test.
[Two successive Y decisions](../../two_six/valve_native_next/README.md) depend on
three samples by one walker. Editing the first answer can reverse
the second decision for arbitrarily large Y.
[A three-way selector](../../two_six/valve_native_priority/README.md) uses
the same launch for a first pass that decrements Y, decrements X
or halts.
[A different digit code](../../two_six/valve_dual/README.md) puts both register
predicates on separate physical sites after every instruction. Only
one sample is needed per decision. Timing and sequencing remain external.
[A transfer between two taps](../../two_six/valve_archive/README.md) copies a live
Y predicate into the next X test. A fixed sequence of equality checks
turns a two-step halt into a countdown of arbitrary length. The timing
and comparison protocol is external.
[Five fixed transfers](../../two_six/valve_nor/README.md) implement NOR by the
duration of a sequence of equality tests. This gives a uniform
observer for every finite two-counter table and all instruction
counts. It still uses a moving scanner and external dividers.
[A one-tick warning](../../two_six/valve_dual_pulse/README.md) lets an observer
reverse a decision while preserving the time of its first acceptance.
[A two-sweep encoding](../../two_six/valve_square/README.md) restores a legal
computation on the changed row. Recovery uses external requests.
A direct implementation by exact suffix returns of the Rule 30
diagonal scan has a proved capacity limit.

[A restoring four-instruction loop](../../two_six/valve_rotor/README.md)
reuses the same eleven cells every 64 ticks in a moving frame.
Its alarm tests X positive and Y zero on arbitrary natural inputs.
[A stationary detector](../../two_six/valve_fixed/README.md) checks the same
condition with five cells at tick 7. The finite input uses a
logarithmic number of cells in the larger counter.
[A four-site version](../../two_six/valve_joint/README.md) reports at tick 11.
Its two control bits can be changed independently, with a proved
alarm trace for every assignment.

[A seven-tick Rule 30 panel](../../two_six/tile/README.md) now computes
both positivity tests and every candidate arithmetic result on one
finite input. An external controller still selects the output, copies
it into a fresh panel, and supplies the next instruction.

[A physically selected eight-tick instruction](../../two_six/cell/README.md)
removes the external choice of lane. A single installation emits
the next label, all register digits and a sampled destination-halt
bit. Each output has its own physical copy of the decision. The
remaining task is to produce the next installation autonomously.

[One decision can instead control the whole instruction](../../two_six/chain/README.md).
A single physical test at tick one selects every output in an
arbitrarily long stream. Its destination-halt bit reaches site 0
on tick 17. Earlier high bits still require timing qualification.

[A fixed four-cell receiver](../../two_six/alert/README.md) now stays quiet
through tick 12 and reports the chosen exit at tick 13. A single
decision controls this event and the entire subsequent stream.
On a particular nonhalting input the receiver first fires at tick
38, so the deadline cannot simply be removed.

[A seven-tick closing gate](../../two_six/final/README.md) routes the final bus
command to a stationary 17-site detector. It is silent forever on
that same nonhalting example. For every program, the record encodes
the full next state and the detector fires exactly for a halted
destination. A new instruction still requires reloading.

[Two successive instructions](../duplex/README.md) can also use
separate base-four registers. A physical X test controls an INC
or DECJZ of Y. A second terminal cell distinguishes a failed Y
debit. This works for all register sizes on one installation.
The returned digits still arrive at staggered times.

[Opposite updates on Y](../duplex_signed/README.md) now work on the
same bank. Both X exits execute a second instruction. A fixed
17-site alarm reports a failed Y debit even when the X answer is
reversed at the actual handoff.

## What works

| Result | Verified range | Remaining restriction |
| --- | --- | --- |
| [Three-state detector](../../double_tape/three_sync/README.md) | One fixed pattern reports the selected state at 3232-tick instruction boundaries and nowhere else. | An infinite program needs a supplied sequence of ternary maps. |
| [Stationary arithmetic alarm](../../double_tape/station/README.md) | A geometric test and a carry chain can start an alarm every 606 ticks, or leave it silent forever. | The terminal signal is retained. Further arithmetic needs a new interface. |
| [Stationary three-state control](../../double_tape/three/README.md) | Two stationary state bits and two control bits support all 27 maps and 162 single-pin branches. | The future instruction stream and pins are supplied externally. |
| [Recurrent alarm](../../double_tape/receiver/README.md) | One fixed site sampled every 11 ticks can trigger an all-time four-cell detector after arbitrarily many failed samples. | The source of a repeated arbitrary-program halt signal remains open. |
| [Counter race](../../compass_growth/counter_seal/README.md) | A fixed detector distinguishes X > Y after a simultaneous countdown. | The program and the observed test are specific to the comparison. |
| [Stored arithmetic](../../two_six/valve_alu/README.md) | All five modes and both zero tests use physical Rule 30 samples on one orbit. | The external observer schedules their reads and writes. |
| [Every finite X-zero trace](../../double_relay/overview/README.md) | A fixed program realizes any nonempty finite sequence at a shared DECJZ. One answer can change every later visit and stationary detection. | A common ruler covers all trace lengths, but the number of remaining groups decreases. |
| [Physical selector on a stored orbit](../../two_six/valve/README.md) | For every instruction, three low-digit bits and one axis determine the actual zero answer after 77 ticks. | An external controller still schedules each launch and write. |
| [Guarded stationary alarm](../../double_tape/alarm/README.md) | One raw bit at tick 8n with a high neighbor suffices for a fixed 17-site detector. A low answer is silent forever. | One scheduled question per installation. |
| [Delayed readback](../../two_feedback/rear/README.md) | A stored bit drives the program bit from 326 cells away. Two raw inputs feed a repeated NAND on a periodic exterior. | The two outputs agree after the first gate and then alternate. |
| [Changing totals](../../double_relay/overview/README.md) | The live DECJZ receives pairs in X or triples in Y. A single instruction choice can change all subsequent totals and the fixed detector result. | The number of groups decreases each round. |
| [Stationary comparison](../../compass_growth/counter_compare/README.md) | After n transfers or debits, site 0 holds the actual next decision at a common time for every split of the same total. | The origin is calibrated for a chosen visit. Later detector hits are possible. |
| [Stored edge window](../../two_six/rail/README.md) | Every table and both inputs. A sufficiently wide prefix from the rightmost one recognizes a halting record without a clock or earlier samples. | The external reader needs unbounded width. |
| [One-cell multiplexer](../../double/live_mux/README.md) | Simultaneous X and Y tests can select each instruction bit at one site every 96 ticks. | A timer and horizon-dependent installation remain. |
| [All 256 live transfers](../../two_feedback/cross/README.md) | Every map of low Y and a program bit takes 6,552 ticks. The next map uses the previous physical result. | The schedule is preloaded, X decreases, and Y above one drains. |
| [Repeated branch](../../double_relay/overview/README.md) | One stationary detector covers arbitrarily many returns to the same DECJZ. Both copy and doubling occur on one ordinary run. | The program reduces the remaining amount each round. |
| [Periodic borrow](../../double_tape/infinite/README.md) | A finite patch on fixed tails supplies every precision of a live base-four decrement or hold. | The physical joint-zero flag moves, and the result needs a new loader. |
| [Persistent input record](../../two_six/pilot/README.md) | For every table, a whole-support observer checks a partial register history without recomputing an initial trajectory. | Its readout is unbounded in space and computation. |
| [Joint tests](../../double/live_triple/README.md) | Both zero tests can select any instruction at each label. One column and one phase suffice to read a bounded run. | The initial row depends on the execution horizon. |
| [Single-column grid](../../double/live_mirror/README.md) | The trace of site 1 and the label count give all labels, zero tests and sampled results through any finite horizon. | The observer counts intervals. Installation still uses the horizon. |
| [Sparse alarm](../../compass_growth/counter_beacon/README.md) | The first test in a stored program has a stationary deadline. First light measures the selected register. | Only the first decision has this deadline. |
| [Delayed write](../../double_tape/panel/README.md) | A geometric endpoint commands an infinite base-four borrow chain on fixed periodic tails. One physical edit changes every sufficiently long result. | The input schedules one operation. |
| [Stationary record of edits](../../compass_growth/counter_guard/README.md) | One site reports interventions at all test visits in a chosen prefix. A longer guard excludes earlier hits for a selected visit. | The calibrated signal reports a change to the test. It does not by itself tell which exit was taken. |
| [Unbounded borrow](../../double_tape/cascade/README.md) | A geometric zero launches a physical borrow across an arbitrarily long base-four operand. | The final altered operand has no proved automatic reload. |
| [Base-six history](../../two_six/log/README.md) | One program-independent Boolean function of the current support detects halting for every table. No clock or earlier samples are supplied. | The observer can inspect an unbounded history and replay a candidate root. |
| [Finite instruction grid](../../double/live_grid/README.md) | Every table and input through any prescribed horizon with a local return rule. Its radius depends only on the label count. | The installation and lag table depend on the horizon. |
| [Programmable handoff](../../compass_growth/counter_delay/README.md) | A single input site can delay a chosen handoff without changing any decoded instruction. | The stationary timer is supplied in the input. |
| [Two-way control](../../two_feedback/switch/README.md) | Both a live label and Y can change one another under a fixed stationary detector. | Their XOR has autonomous dynamics, and high Y drains. |
| [Byte update](../../double_tape/byte/README.md) | A physical zero flag controls an eight-bit increment or decrement with individually causal carries. | Output bits arrive at staggered times after the transfer. |
| [Short stored program](../../two_ray/short/README.md) | Every finite table, both registers arbitrary, every step. A 14-tick physical selector computes the zero branch. The table, active label and unary registers are present at successive checkpoints. | An external reader discovers checkpoints. It uses unbounded timing and spatial reach. |
| [Single-answer intervention](../../two_ray/reply/README.md) | For every table the post-test row recovers the old program and registers even after flipping the answer. The new label changes exactly for distinct test exits. | Register arithmetic is unchanged by the edit. The external reader selects dates. |
| [Unit-speed observer](../../compass_growth/counter_walker/README.md) | The retained state is just a position and direction, with speed at most one cell per tick. | The outbound turn test still reads the whole crop. |
| [Live label](../../two_feedback/branch/README.md) | Both label values and every X,Y share the command cells. A physical zero result can redirect the label. | The Y trajectory is independent of the label. |
| [Stored program and clock](../../compass_growth/counter_stored/README.md) | Program, operands and a single gated alarm suffice at every tick. | The external observer reconstructs data from the full row at reload. |
| [Scheduled transfers](../../two_feedback/boundary/README.md) | Both natural inputs and editable zero responses share a finite-state register. | Only Y ≤ 3 supports the 60 controlled maps. |
| [Unary growth](../../double/live_lift/README.md) | A single orbit supports repeated growing transfers and a physical test at each empty X. | The observer still selects the delays. |
| [Mixed rates](../../double/live_mix/README.md) | Finite control can alternate division by 2 with payment of 3 and the reverse. | The readout uses moving checkpoints. |
| [Signed control](../../double_tape/gapped/README.md) | The physical zero decision can increment, decrement or hold a three-bit field. | The write occurs at the end of the transfer. |
| [Arbitrary-table growth observer](../../compass_growth/counter_table/README.md) | A second construction recovers the label and both amounts from a moving gate and the extent of a finite row. | Its observer uses the program and arithmetic on the measured extent. |
| [Programmable exits](../program/README.md) | A common stationary detector for arbitrary finite phase tables with three independent comparison exits per phase. | The continuing path alternately drains the two inputs. |
| [Live feedback](../../two_feedback/full/README.md) | A six-instruction machine on every X,Y. The physical zero flag affects later register values. A fixed 137-cell detector accepts exactly Y ≤ X with even X−Y. | A specific update on Y and a single descending X clock. |
| [Four-state programs](../../two_feedback/control/README.md) | Arbitrary finite schedules over 60 transfers and any terminal predicate on the live four-state register. | The schedule is independent of that register. |
| [Four-state feedback](../../two_feedback/quad/README.md) | A single computed zero result controls the higher of two live bits. All natural X,Y are supported under one fixed detector. | Only the low four states repeat after the high part drains. |
| [Choice](../../double_relay/overview/README.md) | A twelve-label program branches on either register. One answer controls later instructions and can change stationary detection. | A restricted family of passes through the unary operands. |
| [Repeated halving](../halve/README.md) | A fixed 67-cell detector accepts exactly the powers of two. Every intermediate source step and all ticks are covered. | The encoder repeats copies of the original input and supplies a dyadic ruler. |
| [Growing reloads](../../double/live_scale/README.md) | Consuming each pair can earn any fixed odd number of increments. The fast program can grow for arbitrarily many passes under a stationary detector. | The observation stride depends on earlier rates. Multiple rates can explain the same physical history. |
| [Residue control](../../double/live_mod/README.md) | A fixed stationary detector covers finite controllers that choose rates and exits by a live residue. | Positive repeated passes depend on the input's finite divisibility depth. |
| [Rate selection](../../double/live_parity/README.md) | A raw cell at zero determines the rate or result. Switching growth modes changes halting on an infinite input family. | A restricted finite controller and a capacity-dependent board. |
| [Unbounded transfers](../../double/live_ladder/README.md) | On one finite installation with odd total the registers trade an increasing amount forever. Even totals take the stationary halt exit. | The later transfers require a moving observer and the halt condition is parity. |
| [Rerouting](../../compass_growth/counter_fresh/README.md) | At every completed growth selector, changing one physical cell redirects the whole following trajectory with unchanged balances. | A moving observer recalibrates on each round. The waits become very large. |
| [Geometric transfer](../../double_tape/geometric/README.md) | A pair of independent amounts moves by (+1,−1) until a real zero controls an additional signed update. | The receiving control register has two bits. |
| [Cascaded write](../../double_tape/control/README.md) | An autonomous decrement changes a real zero result, which controls a fixed target on an unbounded carry register. | The two leading operands have only two bits each. |

## What would close the gap

For a universal program, let the cells themselves qualify the next
instruction and carry a zero decision into the update of an unbounded
register. Either branch must restore that same interface, with a
literal alarm that stays silent between instructions. A single fixed
universal source program would suffice if its input compiler, return
invariant and alarm were all verified.

For the [original stored encoding](../../two_ray/overview/README.md), a bounded strip along the advancing edge
provably loses information about halting, even if it is observed
forever. Searching for an unqualified word anywhere in space fails
on the same encoding. [The two obstructions](../../two_ray/overview/README.md#two-limits-on-detecting-halt)
leave open a physically stationary detector. The [shortened encoding](../../two_ray/short/README.md)
now provably separates the orbits of distinct inputs. None of these constructions establishes
universality.
