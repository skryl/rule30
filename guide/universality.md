# Paths to universality

[Reading guide](../README.md#reading-guide) · [Universality approaches](https://rule30.computer/#proof) · [Book, p. 251](https://rule30.computer/rule30-computer.pdf#page=251) · [Interactive circuits](https://rule30.computer/#circuits)

## Where does the computation happen?

**Rule 30 universality remains open.** For an autonomous simulation, we
want one construction to meet all four conditions on the same runs.
A universal source program alone cannot tell us how much work its
physical implementation performs.

| Construction | Universal source | Input and feedback in Rule 30 | Reusable memory | Fixed physical alarm |
| --- | --- | --- | --- | --- |
| [A delayed low digit](https://rule30.computer/rule30-computer.pdf#page=324) | A computed product selects an increment. | The new low digit controls the same digit 628 ticks later. | Four digits can be read together. A second independent instruction using the delayed result remains open. | A finite version has a stationary detector. The continuing version uses a moving observation. |
| [Two repetition trees](https://rule30.computer/rule30-computer.pdf#page=330) | Every fully quantified Boolean formula. | Two descriptions install one finite row. Each enabled record updates a five-state computation. | The prepared row can be exponentially long and supplies the full program. | The first of two 16-cell words reports the answer at a fixed location. Later occurrences are unrestricted. |
| [Two independent readers](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md) | Every two-counter program and input through a fixed 719-label interpreter. | Each probe reacts only to the cells it reads. They synchronize on coincident pulses. | The distance between probes can grow without bound. They choose each next visit. | Exact at their meetings. A [nonhalting run](https://rule30.computer/rule30-computer.pdf#page=308) copies every fixed neighborhood of a terminal meeting. |
| [A chain of transfers](https://rule30.computer/rule30-computer.pdf#page=284) | Every two transfers compute a [Toffoli target](https://rule30.computer/rule30-computer.pdf#page=285) from the current cells. | A prior output affects the next wait. [A finite patch](https://rule30.computer/#proof?lab=join) can [join eight paths](https://rule30.computer/rule30-computer.pdf#page=286) forever. | [Two computed results](https://rule30.computer/rule30-computer.pdf#page=287) can select a deeper record. [One word](https://rule30.computer/rule30-computer.pdf#page=288) survives repeated scans. | [One probe at a time](https://rule30.computer/rule30-computer.pdf#page=310) can signal bounded access. A program halt remains open. |
| [A west-moving gate](https://rule30.computer/rule30-computer.pdf#page=291) | A nonlinear six-input gate every eight ticks. | Its answer supplies the first input on the next visit. | The growing word preserves every initial bit. A change 1,024 cells away reaches the feedback input. | No test for program termination. |
| [A returning scanner](https://rule30.computer/rule30-computer.pdf#page=269) | Two successive writes per scan. | A comparison chooses the next address. [Four moving cells](https://rule30.computer/rule30-computer.pdf#page=270) predict an adjacent answer. | Unbounded addresses on one row. [One moving record](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerial.md) can signal that the set of addresses is bounded. | [Every finite launch witness](https://rule30.computer/rule30-computer.pdf#page=271) recurs across all inputs with unbounded read delay. |
| [A changed count](https://rule30.computer/rule30-computer.pdf#page=260) | One debit followed by a [chain of OR or NOR gates](../research/bobbin/relay/TWIN_GATED_PARITY_WAVE.md). | Each result supplies the following input. | A result differing from the background can generate [registers of every width](../research/bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE.md). | [Two moving readers](https://rule30.computer/rule30-computer.pdf#page=261) test zero or equality by meeting. |
| [Three live bits](../research/coupler/stripe_select/BANK_RELAY.md) | One recurring nonlinear operation. | A physical pulse launches two transfers. The first inputs control the delays. | Three taps of a growing register repeatedly produce all eight inputs. Later triples follow a fixed cycle. | Two launches can share a final emission. No general stop test. |
| [Five-rule compiler](../Rule30/BobbinLogicReturnCallsTag.lean) | Arbitrary cyclic-tag programs through a chosen number of instructions. | This proof is about Bobbin itself. The full physical simulation is open. | Twelve sweeps per instruction. Controls for later instructions are prepared in advance. | Queue exhaustion is exact for the chosen bound in Bobbin. |
| [Bit-controlled count](../research/bobbin/relay/GROWTH.md) | One unbounded count and one control bit. | The current bit chooses a signed update and the next bit. A zero comparison can restart with a fresh count. | All 36 tables, with a guard on decrement. The reset loses the previous magnitude. | External moving observations. |
| [Meter](../Rule30/LampStopOctaveMeterSelect.lean) | Finite signed comparison. | The first request and its stored bit choose the input. A control bit contributes signed changes. | The number can go below zero and return before the final comparison. | A 536-cell word fires exactly for a positive final count. No request gives permanent silence. |
| [Three instructions with Octave](../research/general/lamp_stop/OCTAVE.md) | Any two-counter program. | Read each starting counter once in binary. The first branch affects the second scan. | The register identifies the destination after three steps. Preserving the full updated pair is open. | Exact for a stop by step three, including earlier stops. |
| [Two linked divisions](../research/track/spool/quotient.md) | A specific pair of decrement instructions. | Every later marker is computed from the first array. An edit to a generated high changes the next result and the alarm. | Both updated values have a physical encoding. A new pair of operations still needs a fresh installation. | Fires once exactly when the pair cannot complete both decrements. |
| [15-trit counter](../research/bobbin/relay/FIFTEEN.md) | One scripted counter. | Two independent bits select each operation on a common schedule. | One unbounded count, with all unread instructions restored after each legal order. | The nonzero bit has a moving address and an external schedule. |
| [Two instructions on the Twin board](../research/track/spool/twins.md) | The eight-rule compiler supports the universal interpreter. | A generated high controls the next moving decision. The reader joins displayed cells using fixed masks. | Two complete instructions. The installation reserves space for both. | Exact after the second instruction. The alarm path has a separate copy of the input. |
| [One rewrite and its halt signal](../research/track/spool/forecast.md) | The original fixed eight-rule source. | An incoming strip supplies data once. The generated mark controls the detector. | A scheduled display supplies the new word. Another operation requires an external transfer. | Exact on each newly loaded board. The detector watches −6 through 1. |
| [Eight-rule encoding](../Rule30/TrackPairReadSnapshotOrbit.lean) | Yes, [one fixed compiler](../Rule30/DoubleRelayBobbinTrackFixed.lean) | The initial queue selects a starting time on a common orbit. A padded variant also changes the initial width. | The width tracks elapsed growth. The reader reconstructs the queue operations. | Open for the universal compiler. |
| [Five-rule delayed choice](../research/bobbin/hinge/README.md) and [generated writes](../research/forward_loom_bobbin/dispatch/README.md) | Open | Input bits occur in the row. In the second family each written bit enters the next gate. | A two-bit source counter in the first family, one live physical bit in the second. The instruction stream is finite. | Yes, on prepared families. The detectors watch `01` and `0011` respectively. |
| [Direct two-counter transfer](../research/penta_toll_swift/ripple/README.md) | Two counters are universal. The transfer covers selected programs. | The bit at site 5 returns after a NAND operation and affects the next turn. | The longer queue loses its order. One example counts from 0 to 4 before the first mismatch. | A finite transfer has a measured report. A general alarm is open. |
| [Fourteen-phase comparison](../research/general/sparse_tag_frames/README.md) | No. The language is decidable and nonregular. | The input determines the prepared comparisons. | The [reader](../research/general/sparse_tag_shared/README.md) reconstructs source frames externally. | Yes, on every finite input for this table. |

For the five-rule delayed choice, a separate physical circuit computes
the same Boolean table as the source. The experiment with generated
writes gives a more direct causal test. In its parity example, changing
any single intermediate write reverses the final alarm at sites −2 through 1.
The next hurdle is to preserve that dependence while storing, rewriting
and rereading data without a preset bound.

The [research handoff](../research/project/handoff/README.md) records the latest proof checkpoints and open integration tests. The [book comparison](https://rule30.computer/rule30-computer.pdf#page=252)
summarizes the distinctions. A [Rule 60 control](../research/general/rule60_control/README.md)
illustrates how much a width-based observer can do even with a linear update rule.

### Where the readers still help

The [one-reader construction](https://rule30.computer/rule30-computer.pdf#page=299)
checks when it crosses a fixed line. Reading the stop cell everywhere on
that line would accept programs that run forever. In the
[small example](https://rule30.computer/rule30-computer.pdf#page=300)
the first skipped argument has a genuine stop command. The running program
only visits even arguments. Even a [finite controller](https://rule30.computer/rule30-computer.pdf#page=301)
watching the entire western half-line with a fixed extra margin cannot
pick out every genuine visit on a particular infinite run.

[Two readers](https://rule30.computer/rule30-computer.pdf#page=302)
remove the line test. Each moves at most one cell per tick. One detects
the instruction and the other signals the end of the return trip.
In this version their shared controller reacts to either reader
immediately, even when they are arbitrarily far apart.

[Independent readers](https://rule30.computer/rule30-computer.pdf#page=303)
can turn separately and meet at one cell on a single tick. In the
[latest version](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md),
the two readers send pulses along their return paths. At their unique
coincidence they read a stop bit or start the next instruction.
Neither touches the automaton. Their paths still do essential work.

* [Two rigid motions](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_FIELD.md)
  reproduce all the cells they sample. This simpler field gives the
  same visits, instructions and halting answers with the same readers.
* On [actual Rule 30 rows](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
  a nonhalting run copies any fixed window around a halt, even with a
  fixed grid alignment. The test can look arbitrarily far west. The
  copy rules out an alarm required to occur within a bounded distance
  and time of this meeting. It leaves signals elsewhere open.

The [meeting cell](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_CATCH.md)
now carries the stop bit itself. At a live visit, the
[current instruction](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_LAUNCH.md)
can be read at this very site over a fixed time. A
[separate version](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_TRIGGER.md)
uses one possible pulse time per command. Exactly one pulse appears.
It selects a straight data path. The clock observer still turns on
the first low and the two paths must meet. If the data path is
ignored, the clock passes other complete instructions, including
false stops. Both observers are read-only.

The [adjacent-pair test](https://rule30.computer/rule30-computer.pdf#page=305)
takes the first split of two cells on an outward scan. One order
halts immediately. The other continues. A [54-pair version](https://rule30.computer/rule30-computer.pdf#page=306)
also reads the whole instruction that way. The [return calculation](https://rule30.computer/rule30-computer.pdf#page=307)
shows where the external reference is used.

[Five fixed directions](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL.md)
now suffice with one delayed pulse. Missing the reference gives a false
stop on a specific nonhalting input. A [lower bound](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL_FENCE.md)
rules out finding every turn with finite memory just by watching along
this return. A different [moving pair](../research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_LAG.md)
records a register before the following visit. It still needs the start
signals and an unbounded decoding procedure.

### Which signals need a moving observer?

The [record detector](https://rule30.computer/rule30-computer.pdf#page=309) follows flags launched
on every far clock. It can need arbitrarily many flags at once.
The [serial detector](https://rule30.computer/rule30-computer.pdf#page=310) compares two probes
one at a time. It needs only a fixed number of heads. They can
move two cells per tick and drift arbitrarily far apart. Both
are passive and both recognize exactly when marker depths are
bounded. [One extra high](https://rule30.computer/rule30-computer.pdf#page=311) can set an arbitrarily
late first report. If both input classes keep advancing,
[every finite scene](https://rule30.computer/rule30-computer.pdf#page=319) occurs in both histories.

[A different comparison](https://rule30.computer/rule30-computer.pdf#page=312) finds a particular
target flip without being given its address. It reports precisely when
the two prepared pins encode `u=1, z=0`. Turning this into a general halt
test still requires a computation that produces the stop decision.

### What the cells do on their own

| Result | What still needs to happen |
| --- | --- |
| [One orbit produces every n-bit word](https://rule30.computer/rule30-computer.pdf#page=294) and uses the first mismatch to select the next marker. | Let stored data change the order of addresses, or use the enumeration to recognize a solution. |
| [A computed bit](https://rule30.computer/rule30-computer.pdf#page=263) returns to a growing register. A separate NOR reproduces it every period. | Make the bit control a second independent store. |
| [A remote comparison](https://rule30.computer/rule30-computer.pdf#page=272) can switch every write in a finite stream. | Preserve access to data across successive sweeps. |
| [Two literal inputs](https://rule30.computer/rule30-computer.pdf#page=290) control recurring NAND and OR writes at arbitrary depth. | Route a result to the next operands. |
| [A binary program](https://rule30.computer/rule30-computer.pdf#page=289) determines which of two records receives the first write. | Regenerate instructions from results on the orbit. |
| [Both operands](https://rule30.computer/rule30-computer.pdf#page=283) return after a conditional write. One setting goes through all four states. | Feed new data back into that cycle. |
| [Many receivers](https://rule30.computer/rule30-computer.pdf#page=282) can write one gate result on the same tick. [Try 13 copies](https://rule30.computer/#proof?lab=fanout). | Use the copies to control independent operations that preserve a shared memory. |
| [Zero selects an instruction list](https://rule30.computer/rule30-computer.pdf#page=262). Its two alternatives can be loaded independently of the counts. | Use a result as an operand of a later instruction. |
| [A finite program](../research/coupler/stripe_select/FILTER.md) sends both outputs to a [live comparison](../research/coupler/stripe_bank/QUERY.md). Every lower bit can matter and the entire lower word returns. A surviving one-bit change forces arbitrarily many simultaneous writes. | Get the next request from one of those later writes. |
| [A gate program](../research/coupler/stripe_select/BANK_DISPATCH.md) emits a word and its answer. At [every higher rank](../research/coupler/stripe_select/BANK_RESPONSE.md) changing the answer can exchange hold and toggle. The next operation acts on the earlier result. | [Four cells](../research/coupler/stripe_select/BANK_LATCH.md) already give a second reading that reuses every previous output locally. Get these updates to select the next instruction. |
| [Two live transfers](../research/coupler/stripe_select/BANK_RELAY.md) repeatedly compute c XOR (a OR b). Each later transfer starts at a physical event whose timing depends on the data. | Use the answer as a choice of operation while retaining the other data through the next round. |
| [One fixed orbit](../research/coupler/stripe_bank/DEGREE.md) generates registers of every width. [A recurring selector](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords.md) occupies the lowest register on a second orbit with this property. | Move beyond different phases of the same clock and let the current result choose the next instruction. |
| [Two counts](../research/bobbin/relay/TWIN_GATED_PARITY_RETURN.md) survive a debit, a second read and a conditional change at the checkerboard boundary. The growing word determines both inputs. A [14-cell test](../research/bobbin/relay/TWIN_GATED_PARITY_HEAD.md) finds the first answer on the tracked edge without a clock. | [Two digits](../research/bobbin/relay/TWIN_GATED_PARITY_BANK.md) now control a later update. Make the first decision control the second. |
| [One nine-cell patch](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout.md) copies one input. [Seven cells](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic.md) copy a gate result. Both can supply arbitrarily many receivers on a common tick, repeatedly. [Try 44 or 13 receivers](https://rule30.computer/#proof?lab=fanout). | [A record](../research/coupler/stripe_select/MAILBOX.md) now changes the answer while thirteen receivers copy its old value. Use a later record to control the next round. |
| [A ten-cell receiver](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriority.md) reports the first occupied slot and compares its contents with an old bit. A single moving cell stays high forever on empty input. | Generate the record during execution and preserve a later record for a new read. |
| [Two literal command bits](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPin.md) can set, clear, keep or invert a distant loaded register when their signals arrive. | Revisit a written register or use its readback for another command. |
| [A literal control](../research/coupler/stripe_bank/WINDOW.md) decides whether the western copy of a bit survives from tick 45 onward. [Try both values](https://rule30.computer/#proof?lab=bank). | Use the eastern copy in a new decision without resetting the board. |
| [Four independent arrivals](https://rule30.computer/rule30-computer.pdf#page=266) select a command. [Two linked writes](../research/coupler/stripe_switch/REGISTER.md) act on a separate register. | Feed the changed word to a later instruction before reset. |
| [A locally erased bit](https://rule30.computer/rule30-computer.pdf#page=267) survives at another address. [Two address decisions](https://rule30.computer/rule30-computer.pdf#page=268) drive one common gate. | Make the gate choose another address on the same run. |
| [A computed product](https://rule30.computer/rule30-computer.pdf#page=280) reaches a distant register. [Every adjacent link](../research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTripleFanChain.md) can use a fresh result. | Make one preparation carry the computation through every link. |
| [Three moving bits](https://rule30.computer/rule30-computer.pdf#page=265) perform all 128 triangular gates repeatedly. [Try a gate](https://rule30.computer/#proof?lab=strike). | Let the computed bits choose a later gate. |
| [Two comparisons](https://rule30.computer/rule30-computer.pdf#page=275) feed a write. Its answer [controls a third digit](https://rule30.computer/rule30-computer.pdf#page=277) repeatedly. | Regenerate the comparison inputs and repeat the program. |
| [Two cells](https://rule30.computer/rule30-computer.pdf#page=276) decide whether a word stays bounded or grows indefinitely. [Two writes](https://rule30.computer/rule30-computer.pdf#page=278) can cross any number of empty slots. A [new preparation](../research/coupler/stripe_splice/README.md) sends a write from an occupied slot into another countdown. | Renew this connection without prearranging the next arrival time. |
| [Every triple of words](https://rule30.computer/rule30-computer.pdf#page=293) appears on fixed, widely spaced moving cells for each length. | Recognize and test a candidate on the orbit without choosing its time externally. |

## What two instructions establish

The [Twin board](../research/track/spool/twins.md) starts with two
banks representing the same counters. Each bank has 2^x copies of X
and 2^y copies of Y. A decrement thins the selected markers, while
an increment duplicates them. The two instructions can operate on
different counters. Both must start at live labels.

The board exposes the complete updated binary tapes. A
[generated high in the first tape](../Rule30/TrackSpoolDuoPathWitness.lean)
can redirect the next moving decision. On the same orbit a separate
[stationary detector](../Rule30/TrackSpoolDuoPathJoint.lean) fires
exactly when the second destination is a halt. These paths have
independent copies of the input. The alarm can fire before the
first tape returns. In a [diagnostic run](../Rule30/TrackSpoolDuoPathExample.lean)
one western edit can reverse it while every eastern display stays fixed.

The fixed interpreter executes labels 3 → 4 → 5 on all valid starts.
This two-instruction test therefore cannot decide the arbitrary program.
An autonomous version has to repeat the token transfer and connect
the stopping decision to the same evolving configuration.

The [five-rule source](../research/bobbin/logic_return/Exchange.md)
takes another route. Two finite scripts exchange bits and hand their
sum to a chosen continuation. A proof of reusable control is still
missing. In Rule 30 itself, [physical address selection](../research/general/grid_revisit/INDIRECT.md)
and [repeated reads of computed operands](../research/general/ring_scan/RELEASE.md)
work in separate installations.

## One bit at each rewrite

[The fixed source](../Rule30/TrackSpoolForecastFixed.lean) can
signal halting before the last queue drains. The input to each
controller operation selects a strip of letters at regular intervals.
After each live operation the first high in this strip identifies
the next control letter. In particular, position 162,321 is high
exactly once if the encoded program halts.

A [physical implementation](../research/track/spool/forecast.md)
uses one packet per selected letter to supply both the rewrite
display and a fixed eight-cell alarm. Two arrays with identical
lengths take their zero branch to different labels. Flipping one
generated cell reverses the entire alarm trace. The [transfer
theorem](../Rule30/TrackSpoolForecastReload.lean) uses fresh boards
to execute successive commands. An autonomous construction must
perform the transfer in the cells and keep the detector silent
between operations.

A [different encoding](../research/track/spool/herald.md) adds one
fixed input prefix and uses two highs exactly 18 pops apart, the
first at phase 2. A [third experiment](../research/track/spool/quad.md)
observes two dependent selections on one orbit following the first
substitution. These are different physical preparations.

## Which eight-rule program?

Only one instruction varies in this family of tables. Its payload
matters. The [general compiler](../Rule30/DoubleRelayBobbinTrackFixed.lean)
uses a large fixed word encoding a universal program. The physical
experiments with `01` and `0101` have a simpler outcome. On **every**
Weave input at phase 0 or 4, [a terminating algorithm](../research/track/spool/settle.md)
decides whether the tag queue runs dry. On infinite runs of the
`0101` program, the tape eventually doubles a pure sequence of
`01` pairs on every turn. This proof also covers arbitrary positive
numbers d of repeated pairs, with growth factor d.

A [mixed-input experiment](../research/general/lamp_stop/SHUTTLE.md)
uses the smaller `0101` program. Its tickets become a Weave input
in one pass. On a [single physical orbit](../Rule30/LampStopShuttleRelayResult.lean)
each of the first five configurations is visible on a scheduled row.
An eight-site pattern then pulses every 17 ticks precisely on halting
inputs. This restricted family computes the parity of the number of
zero bits. The last displays use exponentially large delays. A separate
[diagnostic](../Rule30/LampStopSailDriver.lean) changes only the phase
cell at site 117 and reverses the entire future signal.

## What the new physical experiments establish

The examples below test parts of the four requirements. Their guarantees
belong to different preparations. Combining them would require a proof
that one stage actually supplies the next on the same orbit.

| Test | What Rule 30 does | What remains open |
| --- | --- | --- |
| [Eight-rule recurrence](../research/track/ride/README.md) | The whole queue and phase agree through exhaustion or indefinitely on a repeating branch. A fixed 25-cell word reports once on halting inputs. | The layout singles out the decisive input bit. Extend to growing queues whose own operations determine when to stop. |
| [Five-rule contact](../research/bobbin/contact/README.md) | A generated high returns to the head in a four-input experiment. A separate [sensitivity test](../research/bobbin/chorus/README.md) covers arbitrarily many pending highs. | Make repeated queue operations drive the detector. The source power of these five rules remains open. |
| [Addressed tape](../research/hidden_tile/index/README.md) | Marking one site selects a bit stored on a tape. A fixed seven-cell word reports a one. A growing register starts on the same branch. | Make an earlier operation determine the next address. The register starts after the decision. |
| [Two-bit adder](../research/penta_toll_swift/wake_binary/README.md) | A physical carry affects the upper sum and subsequent moving digits. | Scale the arithmetic and supply a stationary halt signal. |
| [Eight-rule expansion](../research/track/ribbon/README.md) | A generated copy changes later choices. Three streams agree with the source tapes for a particular payload. A fixed four-site word decides halting on a restricted family. | Reuse the entire tape for arbitrarily many generations of the universal program. |
| [Five-rule recurrence](../research/bobbin/pops/README.md) | The source admits a finite test for recurring active commands. A growing queue needs an unbounded variety of command histories. | The [current physical controller](../research/bobbin/lanes/README.md) repeats after three turns on every surviving run. More data must reach it. |
| [A literal work tape](../research/general/grid_delay/TAPE.md) | Two instructions update nearby cells and a generated bit selects a further write. | Reach arbitrary addresses with the same operating rule and let a stored result select the next instruction. |
| [A stationary detector](../research/penta_toll_swift/bell/README.md) | Four fixed sites report repeatedly when either input is one. The same runs have clocks with unbounded least periods. | Make a computed stop condition trigger the detector. |
| [Successive digit writes](../research/general/trace_shift/README.md) | Two moving pairs carry an arbitrary finite number of digit updates. One initial bit can change all the selected writes. | Obtain program-controlled updates and a stationary detector. |
| [Conditional arithmetic](../research/general/clock_pipeline/README.md) | Each zero test chooses the sign of the next arithmetic operation. A fixed word reports the final result of finite chains. | In the [indefinite version](../research/general/clock_recurrence/README.md) the flag and prepared remainder repeat within two laps. The number itself must survive. |

## What the external reader verifies

[Lean reduction](../Rule30/TrackPairReadSnapshotTheorem.lean#L69) · [Try the test](https://rule30.computer/#simulator?computer=eight&study=current-row)

One fixed eight-rule cyclic tag system handles all two-counter programs.
The [original encoding](../Rule30/TrackPairReadSnapshotOrbit.lean) gives
each command a unique positive duration on one Rule 30 orbit. A moving
reader follows those commands. A second test of that orbit uses the absolute
location of the right edge and a single block of the current row.

With [one extra cell](../Rule30/TrackPairReadSnapshotWidth.lean), the
trimmed row itself is sufficient. Its width W selects a proposed history.
The reader checks what the eight rules append on that history. At a
scheduled width it tests at most ⌊log₂ log₂ W⌋ consecutive cells near
the right edge for zeros. The width calculation and finding both ends are
external work. A successful test proves halting. Every halting input succeeds
arbitrarily late. This makes eventual acceptance Σ₁⁰-complete.

A fixed local alarm for universal computation remains open. Cook’s
[Rule 110 test](https://arxiv.org/abs/0906.3248) can search for a fixed
word anywhere. Every finite clip on an original Rule 30 queue seed
[replays](../Rule30/TrackPairReadSnapshotOrbit.lean#L35) on every other
input to that table. On the padded seeds every 14-bit spatial and 15-tick temporal word
[recurs](../Rule30/TrackSnapshotCookAll.lean#L50) even on infinite
loops. A [uniformly bounded right-edge window](../Rule30/TrackSnapshotLimitTable.lean#L156)
cannot give the same universal reduction even with the width available.
The [proof plan](../research/project/proof_plan/README.md) describes the more local targets.

## See the difference

The [oscillator experiments](https://rule30.computer/rule30-computer.pdf#page=241)
keep the listener at an absolute site throughout a run. Each tests
a different part of the problem.

| What to try | What it establishes |
| --- | --- |
| [Deliver a runtime write](https://rule30.computer/#circuits?demo=growth&mode=qflag&t=170) | The [generated 0110](../research/watch_head_canal/chime/README.md) reaches a stationary clock. Try all 16 values at four real data cells. Turning off a rule bit makes the identical four readings insufficient. |
| [Catch a generated one](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=118) | [Needle](../research/watch_head_canal/needle/README.md) checks for a one in slot 1. All seven inputs through length two share the same 51-cell layout. A first visit can miss before a later generated head triggers the alarm. |
| [Consume a generated zero](https://rule30.computer/#circuits?demo=growth&mode=qduo&t=66) | [Duo](../research/compass_bell_seven_sound/duo/README.md) reports exhaustion. The same site-0 detector works on four inputs to a different program. Both direct installations use literal switches without a command schedule. |
| [Break at site 0](https://rule30.computer/#circuits?demo=growth&mode=qport&t=3431) | Switch to **Quiet forever** to restore one distant bit. Every cycle then ends in 001. The changed run ends a cycle in 000 for the first time at tick 3,431. |
| [Choose 1,500 quiet trials](https://rule30.computer/#circuits?demo=growth&mode=qport&word=1500&t=19525) | The [period-13 proof](../research/compass_bell_seven_sound/port/README.md) works for every finite delay. Here the initial row is prepared for the chosen time. A universal tag computation needs to supply its own signal. |
| [Wait for exhaustion](https://rule30.computer/#circuits?demo=growth&mode=qpocket&t=69592) | On `10` site 2 misses a beat. On `11` the queue writes forever and that column keeps time forever. [Four sites](../research/forward_loom/quartet/README.md) also allow a late start. |
| [Follow the third visit](https://rule30.computer/#circuits?demo=growth&mode=qbinary&t=157) | Slot 0 misses twice. A newly written 1 returns. On `0001` flipping either the write or the head cancels every future report. [Thirteen inputs](../research/quick_stop/binary/README.md) are covered. |
| [Trigger a live port](https://rule30.computer/#circuits?demo=growth&mode=qfree&word=LIVE%2F123&t=1353) | One diagnostic edit at a chosen trial causes a signal. This shows indefinite sensitivity to intervention. [An ordinary board](../research/quick_stop/chord/README.md) gives a finite set of 67 choices at initialization. |

[Two circulating bits](../research/hidden_tile/ivy_fifo/README.md) give a different
approach. A tag step updates the complete two-cell register once per
turn. A [compressed unary queue](../research/hidden_tile/ivy_literal/README.md)
can grow with the program length, but the program phase supplies
much of its state. A fixed program still needs unbounded independent
storage on this route. The [general Queue](../research/compass_queue/overview/README.md) already
supports arbitrary binary tapes. Its challenge is letting only real
commands trigger a physical alarm. [Chorus](../research/compass_bell_seven_sound/chorus/README.md)
shows how a generated bit can drive a short oscillator and why a
reader still has to pick out its launch.

Each logical step consumes a head, and only a one appends the selected
word. Command times vary. [Sync](../research/watch_head_canal/sync/README.md) uses
a 26-tick sampling grid so commands always fall at the same phase
of a 13-tick clock. The clock visits that phase between commands too.

[An arbitrarily long suffix](../research/quick_stop/shelf/README.md) can sustain an
infinite computation while the output is already settled. Three
initial misses in that layout protect the clock from any initial
change beyond site 464. The challenge is to keep the detector
responsive to marks generated later in the same computation.

The [external reader](https://rule30.computer/#circuits?demo=growth&mode=qreader&t=2305)
uses a single counter. After reading one symbol, it has loaded
196,608. It measures a width and counts down to a new reading.
[One](../research/general/one_counter/README.md) proves the general algorithm. Counter size
and row width can both grow without limit. Removing the timing
test can give [a false positive](https://rule30.computer/#circuits?demo=growth&mode=qalias&t=409600)
on an input that cycles forever.

The [two-tick test](https://rule30.computer/#circuits?demo=growth&mode=qpanel&t=325)
keeps one bit of history. It recognizes the first consecutive
zeros at site 2. This is a physical alarm for every input of
[one three-entry program](../research/compass_queue/flare_panel/README.md).
On [a different program](https://rule30.computer/#circuits?demo=growth&mode=qgrove&t=26923)
the [same fixed test](../research/compass_queue/flare_column/README.md) works after
arbitrarily many complete rewrites. Neither program is a universal
source. [Glass](../research/forward_loom/glass/README.md) covers arbitrary programs
through any chosen finite number of commands. Its two cells move
and require correctly timed readings. Combining the generality of
the reader with the simplicity of the alarm is open.

Run [Bell on input 1](https://rule30.computer/#circuits?demo=growth&mode=bstation&t=396) and pause at tick 396.
A moving observer sees a possible launch. From here, Rule 30 runs
alone. Two cells at 0 and 1 first show `01` at tick 3,740.
[Input 10](https://rule30.computer/#circuits?demo=growth&mode=bstation&word=10&t=136) keeps rewriting and the
same pair stays silent forever. Flip the highlighted cell in the
diagnostic copy to exchange the outcomes. That experiment tests
causation. The original runs need no changes after tick zero.

The other experiments show [all seven short Queue tapes](https://rule30.computer/#circuits?demo=growth&mode=qcycle&t=2140),
[a generated write](https://rule30.computer/#circuits?demo=growth&mode=qfirst&t=14180), [rejected early contacts](https://rule30.computer/#circuits?demo=growth&mode=qsieve&t=3036)
and [a variable-length first pass](https://rule30.computer/#circuits?demo=growth&mode=aperture&t=235).
Each experiment has its own proved input family.

[Queue Twin](https://rule30.computer/#circuits?demo=growth&mode=qtwin&t=11250) and [Switch](https://rule30.computer/#circuits?demo=growth&mode=qswitch&t=12)
isolate causal writes. [Crest Relay](https://rule30.computer/#circuits?demo=growth&mode=brelay&t=2024)
moves the first mark without changing the tape length. The
[record comparison](https://rule30.computer/#circuits?demo=growth&mode=batch&t=14896) and
[counter race](https://rule30.computer/#circuits?demo=growth&mode=shutter&t=886) show two ways to test a
nonregular input language with a fixed detector.

## A causal check on a live Queue

[Queue priority](../research/watch_head_canal/priority/README.md) tests the
first and third positions of a three-bit input. Two independent
sites are the only initial differences on the four allowed tapes.
[Flip the third head](https://rule30.computer/#circuits?demo=growth&mode=qpriority&t=54)
after it becomes visible. On 001 the later report disappears.
On 101 the first head still wins. [A related layout](../research/watch_head_canal/common/README.md)
lets the same edit exchange both outcomes at an identical command
onset. The comparison uses a diagnostic copy. The ordinary alarm
never needs an edit.

[Cadence](../research/watch_head_canal/cadence/README.md) shows why the time of
receipt alone can mislead. Start with three bits, three zeros and
any number of copies of 0010000. Each copy writes another copy.
After the original input, 011 needs seven extra commands to expose
the marked one. On 010 the queue keeps writing forever in silence.
Both share a sender that decides at tick 180. A distance chosen from
input length places every positive receipt inside its first marked
command. This still leaves the problem of letting a generated head
cause that decision.

[Change the marked phase](https://rule30.computer/#circuits?demo=growth&mode=qcopy&t=6578).
Only a generated one can now mark. On 100, the signal leaves
at tick 297. The write finishes at 6,146 and the read occurs
at 6,578. The packet arrives at 55,509. [The proof](../research/watch_head_canal/copy/README.md)
shows an intervention anywhere from the write through the read
reverses the tap and preserves the exact first alarm. The
read is real and the alarm is correct. Their order alone cannot
show causality.

[Three independent input taps](../research/watch_head_canal/triple/README.md)
permit a nonempty intervening append. [Clock rigidity](../research/watch_head_canal/age/README.md)
explains why synchronizing two generated commands is difficult.
At a natural Queue launch, the elapsed strobe count in base eight
reveals the past tape prefix. A [physical Relay](../research/forward_loom/relay_probe/README.md)
uses one selected generated symbol at different times on two tapes
with a common control script. A fully general receiver must also
handle an unknown number of such selections.

[Direct](../research/watch_head_canal/direct/README.md) makes a generated bit
necessary. In the program 1, 00, start on a single one. It appends
one. At tick 98 that new bit reaches the marked command. Suppress
just this cell and the first report at tick 3,378 disappears for
good. On input zero the tape empties. Even though the same site is
high at tick 98, it cannot trigger the detector. The two initial
rows differ at just one site. The patch still prepares a single
inspection time.

[Duel](../research/forward_loom/duel/README.md) connects a generated Queue tap to
a comparison on a nonregular family. Two opposing lengths encode
m and n. A mismatch reports upon comparison. On a tie a generated
bit decides. The construction calculates the contact time from the
structured input. Finding it autonomously is still open.

[Queue Edge](../research/watch_head_canal/edge/README.md) places the inspected
head inside the detector itself after arbitrarily many earlier
commands with nonempty writes. Only one input cell changes.
The shared installation still selects an inspection time.

## Distance, collision and closure

On [Bell's period-fifteen background](../research/compass_bell/seven_edge/README.md)
an untouched row blocks a request every seven ticks forever.
[Lower a single cell](https://rule30.computer/#circuits?demo=growth&mode=bdot&t=1630)
at site 77 + 15n. The first 01 appears at sites 0 and 1 at tick
1,421 + 70n. The [single-site result](../research/compass_bell/seven_dot/README.md)
permits arbitrarily long waits using the input position.

Two disturbances at sites 152 and 182 have a [later joint arrival](https://rule30.computer/#circuits?demo=growth&mode=bcollide&t=3549)
than either disturbance alone. With a [prepared closure](https://rule30.computer/#circuits?demo=growth&mode=bcut&t=1912)
at tick 1,912, the two single arrivals pass and the later joint
arrival is excluded forever. This gives [XOR](../research/compass_bell/seven_socket/README.md)
for every distance using a length-dependent timing strip.

[A generated pair](../research/compass_bell/seven_feedback/README.md) goes a step
further. Two distant input bits set just two cells. For each extra
period of distance add 70 ticks. At tick 5,901 plus that delay, site
2 holds implication and site 17 holds equality. Choose any of the 16
two-input operations on these two new bits. A fixed detector reports
a true output 55 ticks later and stays silent forever on false.
Only three operand pairs occur in ordinary runs, giving eight distinct
predicates of the original inputs. A separate intervention tests every
entry in the gate. The receiver still reads at a time fixed by distance.

[Adjacent Bell operands](../research/compass_bell/seven_duet/README.md)
preserve all four pairs, allowing all sixteen functions of the
original two bits. The selector still has a prepared timing strip.
The [two-defect comparison](../research/watch_head_canal/compare/README.md) drops
that strip for three predicates on arbitrary natural numbers.
The two input positions are independent. The receiver has no deadline.

[Bell Loop](../research/compass_bell/seven_loop/README.md) has ten linked operations
during each transit of a 22-cell patch. A separate one-cell edit at
any link reverses the next bit. The unprepared circuit eventually
reports for all four input pairs. A related growing source,
[Split](../research/compass_bell/crest_split/README.md), has a real phase-15 head and
a two-cell alarm. Its first implementation prepares a closing time.

[Queue Late](../research/compass_queue/flare_late/README.md) proves a stationary
alarm on every input of the table 1, empty. A tick-98 edit can
remove the first bit's contribution without silencing later ones.
For [Duel](../research/forward_loom/weights/README.md), three input weights give
the original contact time without calculating the generated tape.

## Decidable tables with no finite-state test on raw inputs

| Table | Verified scope | Prepared work |
| --- | --- | --- |
| [Sparse with a shared operand](../research/general/sparse_tag_shared/README.md) | Every tape, a linear patch and a physical alarm independent of the passive reader | The first packet list carries every raw input bit. A finite list of signed comparisons loads in sequence. |
| [Rise](../research/compass_bell/crest_rise/README.md) | Encoded signed walks, including exponential growth during arbitrarily many passes before a first mark | A pair of initial populations supplies digits to physical XOR gates. |
| [Climb](../research/compass_bell/crest_climb/README.md) | Every tape of a growing 14-phase table, including silent and late positive examples of equal length | A finite projection supplies pairs of operands. The register compares them every 400 ticks. |


## A fixed detector on every input of a nonregular program

[Try the 14-phase table](https://rule30.computer/#circuits?demo=growth&mode=sparse&t=29784).
A one at phase 3 marks. On input `01`, phase 1 writes seven bits.
One of those bits supplies the first mark. The fixed word
`0010101101010` first appears at sites −12 through 0 at tick 29,784.

* [One new record](https://rule30.computer/#circuits?demo=growth&mode=sparse&word=00000000001000&t=102000)
  marks on command 17. The detector reports at 102,000.
* [One extra bit](https://rule30.computer/#circuits?demo=growth&mode=sparse&word=01000000001000&t=156129)
  makes the queue loop. The detector stays silent forever.

[Lean proves both directions](../research/general/sparse_tag/README.md) for every finite
binary tape. No one-pass finite automaton on the original input can
solve this problem. The installer rewrites the bits as lists of
signs, then installs a packet for each ordered pair within a list.
Rule 30 tests the aggregate imbalance. This program has a decidable
criterion. The simulator runs the tag interpreter separately to
explain the computation. Only the Rule 30 cells determine the alarm.

## What happens if we listen continuously?

In [Queue Canal](https://rule30.computer/#circuits?demo=growth&mode=qcanal&t=1529)
a generated bit controls a packet that can travel through arbitrarily
many relays. [Changing one cell](../research/watch_head_canal/overview/README.md) in a separate
run prevents the packet from leaving. The first mark still comes
early. A [two-input guard](https://rule30.computer/#circuits?demo=growth&mode=qnor&t=1800)
can wait through earlier writes but misses the marked tape `01`.
A [repeating clock](https://rule30.computer/#circuits?demo=growth&mode=qrearm&word=0&t=1296)
has the opposite problem. It reports on an emptying tape without
a mark. In both cases we can test the proposed detector directly.

[Bell growth](https://rule30.computer/#circuits?demo=growth&mode=bgrow&t=4301)
has a correct continuous detector for a particular family of tables.
After 28 commands a generated head triggers a five-cell signal.
[Change a bit](https://rule30.computer/#circuits?demo=growth&mode=bgrow&word=2%2F101101101&t=4330)
and the queue grows indefinitely in a repeating pattern. Both alarms
stay silent on that input. The [proof](../research/compass_bell/crest_growth/README.md)
uses this family’s regular structure.

A [false alarm every fourteen ticks](../research/hidden_tile/siren/README.md)
can persist after an arbitrary finite list of successful population
comparisons. A short 13-site word appears indefinitely. The full
171-site detector remains silent forever. Both situations use a
single fixed pair of backgrounds across programs and inputs.

[Sweep](../research/hidden_tile/sweep/README.md) goes through a whole list of
comparisons even if some of them report. The same 171 sites serve
again after either outcome. On the threshold-one NOR experiments
the proof gives every firing tick. The initial patch contains all
of the comparisons.

## Two ways to read a cyclic tag computation

| Layout | What the cells supply | What the external reader does |
| --- | --- | --- |
| [Bell](../research/compass_bell/overview/README.md), the extended Ring | At every instruction start the head bit and phase feed a one-tick gate. A single cell reports their conjunction for **any table and input**. | [One moving pair, a temporary scout and a timing walker](../research/forward/bell/README.md) tell the reader when to sample one site for three ticks. Some positions and restart distances grow without bound. |
| [Queue](../research/compass_queue/overview/README.md) | A moving program header, head probes and the entire surviving tape at each return for **any table and input**. | [One adjacent pair and three walkers](../research/compass/axle/README.md) recognize both marked ones and tape exhaustion. A separate [continuous test](../research/forward/witness/README.md) detects an empty tape from a moving pair and an external timing marker. |

**Can the reader just watch without steering?** [One counter](../research/general/one_counter/README.md)
suffices if it receives each row once in a fixed order. This detects
marked events on any table with no deadline. The counter and the
length of each row are unbounded. Another [reader](../research/forward_loom/overview/README.md)
sends three signals along physical pulses and sets one external
bit at each activated relay.

[Crest](../research/compass_bell/crest/README.md) now follows Bell without a list of
command times. Its external reader saves a snapshot and chooses the
next pair of cells. In two special cases we can remove the reader.
[Aperture](../research/compass_bell/aperture/README.md) recognizes a generated first
mark at a fixed triple of cells. [Loom](../research/forward_loom/latch/README.md) uses
a finite chain of gates followed by a single-cell alarm. Both exploit
decidable properties of particular programs.

A [Flare receiver](../research/compass_queue/flare_prefix/README.md) handles any number
of leading zero commands before the final input bit. Its fixed detector
checks every tick. The installation depends on the prefix length, and
all those leading commands consume a zero without writing anything.

[Shutter](../research/forward_loom/shutter/README.md) compares two counts n and m.
An 80-tick word at site zero reports n < m. Even equality can yield a
high pulse there, so stopping on the first one would give a false alarm.
The language needs unbounded memory in a one-pass scan of the initial
patch. The underlying comparison is decidable. [Sieve](../research/watch_head/sieve_blocks/README.md)
also permits any number of prior appends on two prepared tapes of
each odd length. A [relay](../research/hidden_tile/relay/README.md) reads arbitrarily
many stored bits. It still needs a way to change those bits.

[A list of records](../research/compass_bell/batch/README.md) gives a finer time match.
Each record holds two bit strings. The source counts the ones in each
field over several generations. Rule 30 compares the low digits with
a [stationary XOR test](../research/compass_bell/xor/README.md). On a mismatch the first
alarm is at tick 100j+1 for a first mark at step j.
The initial row contains digits of the field weights for every test.
A separate [half-adder](../research/hidden_tile/adder/README.md) physically reuses its
sum in a later gate. Extending that connection to every comparison
without loading all the digits in advance remains open.

[Crest Relay](../research/compass_bell/crest_relay/README.md) needs no preselected
arrival time. On tapes made of n blocks of the form b01 followed by a
bit c, the installer copies the n+1 free bits into individual cells.
Site 12 supplies the complement of the active head at each candidate.
The alarm watches only sites −2 to 1, every tick. The criterion is
regular on this family. Outside it, 0101 and 0011 give the very same
installed row despite having different marked outcomes.

[Spacing the blocks farther apart](../research/compass_queue/flare_cut/README.md)
makes the head contact part of the detector. Through the first mark,
the four cells at 7 through 10 read `1101` on misses and `1100` on
success. The first `1100` occurs exactly on the successful trial, even
when tested continuously. On a silent input each trial can still be
made to fire by changing just site 10 in a separate run.

[Strike](../research/forward_loom/strike/README.md) addresses the nonregular condition
`m + b ≠ n + 1`. When changing b can change the decision, a single
length-dependent appointment reaches the actual first marked head
on the positive run. A one-site edit there prevents the alarm.
Outside those two diagonals the comparison fires independently
of the head. The alarm alone would hide this distinction.

[Ribbon](../research/compass_bell/crest_ribbon/README.md) separates those inputs with
a new two-pass encoder for every tape of this one table. At every
live phase-one comparison, site 17 holds the head bit. Its four
neighbors qualify that bit. The resulting five-cell signal and a
separate four-cell alarm 29 ticks later each work on their own.
The encoder exploits a finite-state description of this program
before its first mark.

**Why is halting still open?** One Queue reader can check every tick
after setup. It reports an empty tape when a timing walker is at
the origin and the front cells differ from `01`. The walker and
front can be arbitrarily far apart. Both positions still have to be
tracked externally. A local signal produced by Rule 30 when the
simulated program halts would remove this dependence.

**Compare two signals.** On Bell a generated one reaches the
[marked phase at tick 1,671,969](https://rule30.computer/#circuits?demo=growth&mode=bell&t=1671969).
On an [empty tape](https://rule30.computer/#circuits?demo=growth&mode=bell&word=-&t=97)
the same gate pulses at tick 97. A modified Queue has a [stationary
alarm](https://rule30.computer/#circuits?demo=growth&mode=qcontact&t=134155)
with no false positives on a [one-bit family](../research/compass_queue/station/README.md).
The [growing program](../research/compass_queue/mask/README.md) that appends 011 on
a one has a stationary test for every finite input. Both experiments
use a capture time selected during preparation.

**Can we remove the prepared time?** [Sentry](../research/watch_head/sentry/README.md)
uses the same recurring receiver for both one-bit inputs of a copy
program. It tests a fixed pair on every tick. The one input produces
a signal at tick 25,310 after 861 receiver cycles. The zero input
stays silent forever. The generalization to arbitrary source runs
is open.

**Can a generated one cause the first alarm?** With two different
instructions and a [four-tick clock](../research/compass_queue/fast/README.md), the
first command can be unmarked and write the first marked symbol.
[One stationary pair](../research/watch_head/first/README.md) works on every tape up
to length two. A single-site test at the first write on input 1 changes
the answer. On input 10 the later marked site falls outside the
alarm’s light cone. An earlier generated bit controls the answer.

**Can it stay quiet on a live loop?** With [instructions 10 and 00](../research/watch_head/cycle/README.md),
tape 1 generates the first mark and reports at 2,140. On tape 10
the system alternates between 10 and 010 forever. The same detector
stays silent. This receiver locks into silence by 3,330, which rules
out using that state to wait for a much later positive. A different
[guard](../research/watch_head/sieve_driven/README.md) already rejects four early
contacts before accepting a generated mark on a short tape.

**How far can a program run before its first mark?** A
[three-slot Relay](../research/compass_queue/flare_relay/README.md) permits arbitrarily
many earlier appends, with an equal-length control that continues
writing silently. The initial layout uses the prefix length.
On [Bell Station](../research/compass_bell/crest_station/README.md), the same physical
cell controls the outcome in either direction on two tapes. The
positive always first marks at tick 396. The missing case is a
detector that works on unrestricted computations.

**Can a single row tell us which pulses count?** [Seal](../research/compass/seal/README.md)
reads the two absolute edge positions and a single cell. The edges
encode a candidate history. Checking that history gives an exact answer
on every tick, even if we have never seen an earlier row. The length of
the history check can grow without bound. A local alarm would remove
this external computation. A [control experiment](../research/compass/seal_control/README.md)
replaces the queue with an expanding solid block on a stripe. The
same reader still accepts exactly the same commands on every input.

**Can the program arrange a unique final state?** [Drain](../research/general/drain/README.md)
translates any marked cyclic tag program into one that reaches a
lone one at its final instruction and then empties exactly when the
source hits its mark. On the Rule 30 layout, [two probes](../research/forward/join/README.md)
meeting on a zero detect the empty queue. Their paths still depend
on an external reader. A local signal must carry the distinction
without the probe labels.

**What if the program writes a stop symbol?** The [Siren compiler](../research/compass/siren/README.md)
encodes 0 as `0000` and 1 as `1000`. The first marked one writes `0110`.
Two adjacent ones now persist on the logical tape, even while the
machine consumes a flag and produces two more. A physical cell reports
the write when the reader checks the correct end of the queue at the
right instant. [Compare four outputs](https://rule30.computer/#circuits?demo=growth&mode=siren&t=79873)
at the same address. [Swing](../research/compass/swing/README.md) uses a signed count and
a marked position to recognize the first flag write and later read the
pair back. It can scan arbitrarily many cells within a single tick.

**How small can the detector be?** On the [steering word](../research/quick_library/steer_signal/README.md)
the simulator checks one cell for `10?????????0` at every tick, ignoring
the nine intermediate bits. A match always follows a genuine turn.
Change one input bit to compare [a first signal at tick 485](https://rule30.computer/#circuits?demo=growth&mode=stopcell&t=485)
with [permanent silence](https://rule30.computer/#circuits?demo=growth&mode=stopcell&word=1&t=485).
A [running count](../research/quick_library/pace/README.md) can also trigger a fixed
ten-cell word at a time chosen by earlier decisions. Thirteen ticks later
site 0 reads a [table entry at the computed address](../research/quick_library/lookup/README.md).
These detectors belong to different machines with more limited instruction sets.

**Watch an actual step.** With tape 10 the [reader removes a one](https://rule30.computer/#circuits?demo=growth&mode=tagqueue&word=10&state=1&t=256).
The other zero survives and the [new zero follows it](https://rule30.computer/#circuits?demo=growth&mode=tagqueue&word=10&state=1&t=65792).
Every cell evolves by Rule 30. No observer writes to the row.
The reader chooses which states count as instructions. This choice
can require unbounded memory. A [returning cursor](../research/compass/shuttle/README.md)
can carry that information in its position. A [physical front](../research/compass/beam/README.md)
can end the append if the observer places the sensors.

**Watch a false alarm.** Compare [000](https://rule30.computer/#circuits?demo=growth&mode=tagmark&word=000&t=4704)
and [001](https://rule30.computer/#circuits?demo=growth&mode=tagmark&word=001&t=4704).
At tick 4,704 site 4,823 lights in both. Only on 001 does that pulse
report a marked instruction. An [entire moving history](../research/compass/ring_window/README.md)
can miss the distinction on longer examples.

**Where is the output?** At a genuine marked launch, [one width
measurement](../research/compass/span/README.md) gives the phase and entire tape.
On [Bell](../Rule30/CompassBellOutput.lean) the same row as the gate
output gives the entire program as well. On Queue and the original
Ring we can also invert a marked step at the next launch. This
answers the readout question when the signal timing is known.
A [single forward path](../research/forward/slice/README.md) can also track Queue
without returning to a previous observation. Its timing computations
still involve unbounded integers.

**Can we skip the reader when detecting a halt?** Yes, if a direct
signal works for every input to a fixed universal program. The
observer can still witness the step correspondence. Unfortunately,
[every finite movie of a collision](../research/general/cook/README.md#what-if-we-recognize-a-collision-instead-of-a-word)
recurs on every input of the original Queue at a fixed program.
The [Lean proof](../Rule30/CookScene.lean) also covers Ring and the
original Bell across all its programs. A freely located signal
like Cook’s would require changing the encoding. A prescribed site
allows a [four-bit detector](../research/compass_queue/flare_panel/README.md) on
one three-command program. Achieving this on a universal program
is open. Even an [extra periodic clock](../research/general/cook_clock/README.md) does
not let a test of the current moving row recognize a universal
marked language on either encoding. The same limitation holds for
[any finite memory](../research/general/cook_monitor/README.md) between observations of the
entire moving row. Absolute positions supply extra information.

**Why extend Ring?** For the [original Ring](../research/compass/ring/README.md),
[every three-entry marked program is decidable](../research/compass/triad/README.md).
The first mark, if any, comes within a [logarithmic number of
passes](../research/compass/trim/README.md) in the initial number of ones. A
[complete classification](../research/compass/study_class/README.md) tells which tables
admit a finite automaton reading the input. Those are exactly the
cases accessible to a [finite reader of record colours](../research/compass/ring_color/README.md).
[Three forward cursors](../research/compass_queue/half/README.md) can recognize
a nonregular example on a four-rule family. On Bell the result
extends to [all tapes](../research/compass_bell/half/README.md), even with
[two cursors](../research/compass_bell/tandem/README.md) and two depth records.

**What other tests have been tried?** A [three-timer reader](../research/forward/delay/README.md)
can follow Queue without saving the tape. [Two pulse timers](../research/forward/pulse/README.md)
also suffice. Their delays grow without bound. On one [prescribed
walk](../research/transit/stride/README.md) every fixed-size local test misses
information. A [finite filter at a fixed site](../research/compass_queue/filter/README.md)
and [two readings on a moving path](../research/transit/film/README.md) face explicit
limitations on test programs. A different [active word](../research/watch_head/beacon/README.md)
can change the orbit near both fronts. Every bit can decide whether
a four-rule queue empties or grows forever.

## Six routes in book order

The [reader construction](https://rule30.computer/rule30-computer.pdf#page=295) follows the
[comparison of approaches](https://rule30.computer/rule30-computer.pdf#page=252).
The [local proof obligations](https://rule30.computer/rule30-computer.pdf#page=332)
describe the stronger goal. The first column links to the Lean results for each approach. The [online index](https://rule30.computer/#proof) groups them by research priority.

| Approach | What works | Next step toward local detection |
| --- | --- | --- |
| [A. Cyclic tag systems](https://rule30.computer/#proof?route=tags) | An [external verifier](../Rule30/TrackPairReadSnapshotTheorem.lean) checks candidate histories for a fixed eight-rule table. [Five rules](../research/bobbin/hinge/README.md) give delayed decisions and restricted fixed alarms. | Detect a marked one directly, including arbitrarily late marks. Exclude false positives on every nonhalting input. |
| [B. Simulation](https://rule30.computer/#proof?route=simulation) | [Two full rows](https://rule30.computer/#circuits?demo=growth&mode=fold2&t=957), [any chosen finite depth](../research/forward_loom/carousel/README.md) and [a recurring four-cell ring](../research/double_relay/reel_four/README.md) | Feed a growing region of generated neighbors into successive updates for unbounded time and transfer Cook’s halt event to a physical signal. |
| [C. Two-counter machines](https://rule30.computer/#proof?route=counters) | [A positive transfer](../research/penta_toll_swift/ripple/README.md) reaches a measured halt. [The two-counter route](../research/two/counter/README.md) covers [every finite table](../research/two_ray/overview/README.md) with an external clock and a physical zero gate. [One base-six scan](../research/two_six/overview/README.md) per instruction suffices in the symbolic model. [Eight physical ticks](../research/two_six/cell/README.md) give the selected label, both updated registers and a sampled halt bit on one row. [Halving](../research/two/halve/README.md) and [live zero feedback](../research/two_feedback/full/README.md) have stationary detectors for specific programs. | Let the cells select the next valid register update for arbitrary programs and keep a stationary halt detector silent between instructions. |
| [D. Recurrent memory and control](https://rule30.computer/#proof?route=memory) | A [signed result](../research/quad/fetch/README.md) selects and changes one record. A [feedback loop](../research/quad/shuttle/README.md) reuses its answer. | Repeat the entire read, compute and write cycle over growing storage while preserving every other record. |
| [E. Growing word machines](https://rule30.computer/#proof?route=words) | A [single cell](../research/quick_library/steer_signal/README.md) signals a genuine turn of the growing register. | Encode a universal program whose data survive each rewrite. Make the turn correspond exactly to halting. |
| [F. Arithmetic search](https://rule30.computer/#proof?route=arithmetic) | [One proposed solution](../Rule30/Diophantine.lean) can be tested on each run. | Generate every candidate and repeat the equation test on the same run until a solution is found. |

[Misc](https://rule30.computer/#proof?route=misc) collects the shared
results on logic, information flow and detector limits.

## Simulating Rule 110

[Cook’s construction](https://arxiv.org/abs/0906.3248) establishes
universality for Rule 110. A simulation of those computations that
preserves a recognizable halt event would give us a proof by reduction.

In [the two-row demo](https://rule30.computer/#circuits?demo=growth&mode=fold2&t=957),
each button is one logical cell. Select it to find the physical site
and tick at which the answer appears. The simulator collects these
answers. The Rule 30 evolution never reads the display. The [diagnostic
flip](https://rule30.computer/#circuits?demo=growth&mode=twice110&word=00101%2FX&t=57)
shows that a first-generation cell really can affect the second answer.

[Carousel](../research/forward_loom/carousel/README.md) takes a depth d and computes
three values at that depth before using them in a real gate. It
needs 12^d queries to copies of the raw bits per new arrival. The depth
must be fixed when preparing the run. [Chain110](../research/forward_loom_braid/chain110/README.md)
sends its output to the next gate automatically, but supplies
only one of the three inputs this way. The other two still come from
the prepared row. The missing construction must keep supplying the
right neighboring values without a predetermined final generation.

The [three-cell strip](https://rule30.computer/#circuits?demo=growth&mode=strip110&t=12)
uses zero boundary conditions. The [four-cell ring](https://rule30.computer/#circuits?demo=growth&mode=ring110&t=15)
instead connects the ends. Both return their entire packet on the same
orbit indefinitely. In the ring, start with `0001`. At tick 15, the
four physical cells at sites 3 through 6 read `1101`, the code for
the logical row `1101`. At tick 20, sites 0 through 3 read `1100`,
the code for `0111`. The rows then alternate forever.

The [capacity argument](../research/general/simulation110_capacity/README.md) explains why
the same timing cannot handle arbitrary widths with one returned code
per successor. Rule 110 can erase information that Rule 30 still
retains. One approach is to leave space for history as the region grows.

The [generated clock break](https://rule30.computer/#circuits?demo=growth&mode=bell110&t=22)
uses a new ninth cell to distinguish two blank packets. The six-tick
pattern is local, but its starting site moves. A separate
[69,936-tick return](../research/forward_loom_braid/bell110_clock/README.md)
keeps the clock at site −878. The next step is to let the simulated
program choose when to break it.

## What can run repeatedly?

A [14-tick gate](../research/general/port_write/README.md) combines its own answer with
two physical operands. The input can affect the answer from hundreds
of cells away. The record grows by 16 cells per visit and contains
enough information to recover the history. To turn this into a memory,
let a controller select an old record, modify it and retrieve it
again while leaving the remaining records usable.

Several circuits now make decisions about growing numbers.

- [Choose an amount and test again](../research/watch_head/equity/README.md).
  A larger U increases V by one. Equality increases U by one or two.
  The changed pair supplies the next comparison. From the first
  equality onward the gap is at most two.

- [Choose which amount to change](../research/watch_head/cascade/README.md). The
  result of one comparison changes U or V. A second comparison tests
  both new amounts. Each repeat starts with the original U and V.
- [Keep each change](../research/watch_head/renew/README.md). Both balances survive an
  increment every eight ticks. A comparison of the updated pair directs
  a separate write. The addresses alternate and the same difference
  returns when the comparison repeats.
- [Add or subtract](../research/quad/tally/README.md). Each unit shifts the next arrival
  by 46 ticks. On nonnegative values the zero test decides which of two
  cells to toggle. The instruction sequence still comes from the seed.

Earlier benchmarks isolate individual operations.

- [Both updated registers return](../research/compass/borrow/README.md) every 64 ticks.
  Together they encode a single countdown.
- [Two balances](../research/watch_head/split/README.md) exchange units until one
  empties, then reverse. The lap counter grows. The sum stays fixed.
- A [word-wide test](../research/compass/pulse/README.md) enables an unbounded count
  or preserves the initial number. Every test receives the same word.

In a [Gray-code register](../research/compass/gray/README.md) a newly written digit
decides whether to stop or continue scanning the other word. All
other logical digits survive the write. The same orbit reaches
arbitrarily distant addresses. Both words together follow a single
count. Can a program choose the next operation on that storage?

A [two-record circuit](../research/watch_head/route/README.md) computes which record
to change. The next sweep uses the change and restores both records.
In a [second circuit](../research/watch_head/pipe/README.md) the newly written value
chooses a destination on the next sweep. On a [growing tape](../research/forward/storage/README.md)
one write determines the next address, but all old writes recur
unchanged. A [growing bank](../research/forward/wall/README.md) rewrites earlier records
and uses them within each controller. A [traveling pulse](../research/quad/transfer/README.md) can take a
different command from each record and preserve the rest of the tape.
Can a later pass use the updated records as its own commands?

| Initial row | What Rule 30 does | Limitation |
| --- | --- | --- |
| [One changed cell on a period-20 background](../research/general/ruler/README.md) | Visits infinitely many counter digits, each infinitely often. A block carrying each digit controls the next one. | Carries follow a fixed schedule. |
| [Five register bits and 43 program cells](../research/general/programmable/README.md) | Repeats any three-input gate or two linked two-input gates every 2,048 ticks. The second gate can read a value the first gate wrote in the previous round. | The two writable bits return after at most four rounds. |
| [Two input cells and an unchanging program](../research/general/chain/README.md) | A selector controls whether three or four writes occur before a read. The result feeds the next selector forever. | One bit crosses each stage. |
| [Conditional tests](../research/general/branches/README.md) | A bit selects between two polynomials. A zero test writes the bit for the next instruction, indefinitely. | The same operands return each round. |
| [Countdown with four raw data sites](../research/general/control/README.md) | A Toffoli acts on each positive step or once at the exit. A separate chain lets a computed bit adjust a later operand. | The operand is used up or reloaded unchanged. |

## Limits on proposed constructions

The [two-word scan](../research/compass/sweep/README.md) reaches arbitrary depths.
Under a [ternary interpretation](../research/compass/trit/README.md), it transfers
a digit and uses it to choose a branch. On a single board, any two
initial ranks eventually have a common future. For each fixed
computable predicate of the moving row, eventual acceptance in
this family is decidable. This conclusion uses a constant that
depends on the predicate. It leaves other boards, other updates
and tests at fixed absolute sites open.

**[Watched deadline](../research/watch/deadline/README.md).** With the specified
period-seven left half, the first `01` at sites 0 and 1 is before
4 × 123⁸⁷ ticks or never occurs. This holds even for an arbitrary
infinite right half. The growing hexadecimal word therefore has
a decidable stop test.

**[Read the proof plan](../research/project/proof_plan/README.md).** Lean verifies the reduction to
whole-tape passes and a bound that rules out the current alternating left
background for fixed-window universality. The main open step is an
autonomous Rule 30 implementation of the pass. Lean rules out the proposed
two-bit lookup table at both pilot clocks.

**[General alarm restriction](../research/project/proof_plan/README.md#which-alarms-could-work).**
For every finite patch between periodic tails, Lean proves a linear
bound on the number of ticks needed to decide whether a stationary
`0`, `1` or `11` will ever occur. These three markers cannot report
universal halting under a computable encoding.

**[Five-cell alarm exclusion](../Rule30/Plan/Header.lean).** Lean proves that
the pilot cannot be implemented on every input by a five-cell header,
distinct fixed blocks of width 1–6 and a left period of length at most
four if the halt detector lies inside the header. The result allows
any right period, any input-dependent trailer and any pass clock.

## What remains open

For the cyclic tag route, the [source theorem](../research/project/proof_plan/README.md#1-fix-the-theorem-and-the-source)
uses a fixed program and a marked instruction. An externally reconstructed
sequence of valid commands can certify the simulation. A detector must
still recognize exactly the marked runs on its own, including marks on
instructions that append nothing. It must never fire on any unmarked run,
even during initialization or between steps.

For comparison, Cook's [Rule 110 construction](https://arxiv.org/abs/0906.3248)
uses a compiler and a proof that the encoded structures compose indefinitely.

---

[Proof plan](../research/project/proof_plan/README.md) · [Theorem index](proofs.md) · [Back to the guide](../README.md#reading-guide)
