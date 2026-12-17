# Circuit directory

[Reading guide](../README.md#reading-guide) · [Run the simulator](https://rule30.computer/)

**Reading the simulations.** Each animation computes Rule 30 from an initial
row. A diagnostic flip changes one site after the indicated sample.
The nearby visits in the browser let you inspect individual gates. The
proofs of simultaneous sweeps and archive checkpoints use much longer
waits. For example, the first archive interval exceeds 2<sup>36000</sup> ticks.

## What triggers a fixed alarm?

| Run the experiment | What to try | Proof |
| --- | --- | --- |
| [Two reports in one window](https://rule30.computer/#circuits?demo=growth&mode=qduet&t=2936) | On `11` the same thirteen cells report at ticks 221 and 2,936. Try `11/1` and `11/3` to remove either report. | [Proof](../research/compass_queue/flare_retry_duet/README.md) |
| [A mark stored forever](https://rule30.computer/#circuits?demo=growth&mode=qmast&t=3733) | On `G/01` a generated head turns on a permanent signal. Flip the head to keep the receiver silent. | [Proof](../research/hidden_tile/mast/README.md) |
| [A grandchild triggers a fixed alarm](https://rule30.computer/#circuits?demo=growth&mode=qrunway&t=27326) | Trace `10` through two generations. One fixed detector covers every input of length zero, one or two. | [Proof](../research/compass_queue/flare_runway/README.md) |
| [A four-cell program change](https://rule30.computer/#circuits?demo=growth&mode=qendless&t=4914) | On `10` the new program alternates `10` and `010` forever. The detector stays silent. Try `1` for a mark. | [Proof](../research/compass_queue/flare_runway_live/README.md) |
| [Four triggers, one two-cell alarm](https://rule30.computer/#circuits?demo=growth&mode=qcanopy&t=33533) | Preview the start of a long return. The first `01` at the origin has four possible dates, all verified by Lean and full scans. | [Proof](../research/watch_head_canal/runway/README.md) |
| [Two changes bring the signal back](https://rule30.computer/#circuits?demo=growth&mode=qrestore&t=33415) | Change two cells on `10`. Each edit by itself stops the packet. Together they restore a report without a valid marked command at the old launch. | [Proof](../research/watch_head_canal/runway/README.md) |
| [When an alarm bypasses its head](https://rule30.computer/#circuits?demo=growth&mode=qfork&t=770) | On `11` the detector still fires after the head is changed. Compare `10` to see a successful veto. | [Proof](../research/watch_head_canal/fork/README.md) |
| [Remember the previous sample](https://rule30.computer/#circuits?demo=growth&mode=racorn&t=42) | Two samples drive a reusable receiver. Change the first sample and watch the second report move. | [Proof](../research/hidden_tile/acorn/README.md) |
| [A generated head on every visit](https://rule30.computer/#circuits?demo=growth&mode=bwell&t=588) | Follow the first eight samples. Changing one head reverses every later sample on the moving path. | [Proof](../research/compass_bell/seven_well/README.md) |
| [Two consecutive lookups](https://rule30.computer/#circuits?demo=growth&mode=bchain2&t=1903) | The result of a test physically selects the next table entry. Flip the first key and compare the second answer. | [Proof](../research/compass_bell/crest_selector_next/README.md) |
| [Two moving columns at their limit](https://rule30.computer/#circuits?demo=growth&mode=rpair&t=22) | The two rows track a periodic wall for 21 updates. At tick 22 one of the two central cells must break away. | [Proof](../research/watch_head_canal/diagonal/README.md) |
| [A growing queue](https://rule30.computer/#circuits?demo=growth&mode=qgrow&t=63810) | On `10` a generated one writes the marked child. Compare `01` and `11`. Both grow forever while the detector remains silent. | [Proof](../research/watch_head_canal/lane_growth/README.md) |
| [A packet sent home](https://rule30.computer/#circuits?demo=growth&mode=qlane&t=63834) | Follow the first three of 63,823 hops. Flip one cell four ticks before the child reaches the station. | [Proof](../research/watch_head_canal/lane_full/README.md) |
| [Two tries at one instruction](https://rule30.computer/#circuits?demo=growth&mode=qretry&t=790) | Flip a generated head on `2/01`. The moving 22-cell reader stays silent. The fixed alarm arrives 77 ticks late. | [Proof](../research/compass_queue/flare_retry_tags/README.md) |
| [A false alarm](https://rule30.computer/#circuits?demo=growth&mode=qseed&word=000&t=1022) | After `000` empties, the detector still reports. Inspect the extra cells and compare `10`. | [Proof](../research/watch_head_canal/dock_seed/README.md) |
| [A remote Queue mark](https://rule30.computer/#circuits?demo=growth&mode=qspan&t=786) | On `4/11` flip the generated one and measure the delay. On `4/01` the receiver never fires. | [Proof](../research/compass_queue/flare_span/README.md) |
| [A race between phases](https://rule30.computer/#circuits?demo=growth&mode=qfront&t=643) | Vary the background phase. Each seed achieves the earliest possible arrival on this wall. | [Proof](../research/watch_head_canal/frontier/README.md) |
| [Wait for a disturbance](https://rule30.computer/#circuits?demo=growth&mode=rdrum&t=451) | A high cell is masked two ticks before the trial. Clear the bit at the trial to change its neighbor. The rest of the incoming front can still trigger the alarm. | [Proof](../research/hidden_tile/drum_decision/README.md) |
| [A switch that rewrites itself](https://rule30.computer/#circuits?demo=growth&mode=rlive&t=186) | Each NAND result controls the next read. Try clearing the datum on an enabled round, then on a masked round. | [Proof](../research/hidden_tile/live/README.md) |
| [A register with four commands](https://rule30.computer/#circuits?demo=growth&mode=btwist&t=84) | Try `IX`. Flip the bit generated during I and watch X consume the new value. | [Proof](../research/compass_bell/seven_ripple/README.md) |
| [Count by travel time](https://rule30.computer/#circuits?demo=growth&mode=btorch&t=47678) | Compare `101/2/4` with `101/2/2`. The same input arrives on time and only the second gate accepts a tie. | [Proof](../research/compass_bell/seven_torch/README.md) |
| [Read the head itself](https://rule30.computer/#circuits?demo=growth&mode=bglimpse&t=598) | A bit at site 17 reaches the detector through its complement. Flip either stage and the report reverses. | [Construction](../research/compass_bell/crest_glimpse/README.md) |
| [Use a collision result](https://rule30.computer/#circuits?demo=growth&mode=bselect&t=5901) | The distant inputs have just computed equality. Flip only that new cell before a second gate reads it. | [Construction](../research/compass_bell/seven_feedback/README.md) |
| [Program the next gate](https://rule30.computer/#circuits?demo=growth&mode=bpair&t=5956) | Choose any of 16 tables on implication and equality. Three of the four operand pairs occur naturally. | [Construction](../research/compass_bell/seven_feedback/README.md) |
| [Queue half adder](https://rule30.computer/#circuits?demo=growth&mode=qsum&t=20) | Use the sum and carry as the starting state of a program. Compare `11/ssss` with `10/scms`. | [Construction](../research/compass_queue/flare_twin/README.md) |
| [Three Queue taps](https://rule30.computer/#circuits?demo=growth&mode=qthree&t=23) | Apply six swaps to a three-bit test. Only 010 produces a report. | [Construction](../research/compass_queue/flare_three/README.md) |
| [First of two heads](https://rule30.computer/#circuits?demo=growth&mode=qpriority&t=54) | Flip the later tap. On `001` the report disappears. On `101` the earlier mark still wins. | [Construction](../research/watch_head_canal/priority/README.md) |
| [Shared clock](https://rule30.computer/#circuits?demo=growth&mode=qcommon&t=54) | Reverse the third head after two ordinary commands. Watch the same two detector cells. | [Construction](../research/watch_head_canal/common/README.md) |
| [Read after a write](https://rule30.computer/#circuits?demo=growth&mode=qcopy&t=6578) | Flip the generated bit. The read changes, yet the packet still arrives at tick 55,509. The earlier decision caused it. | [Construction](../research/watch_head_canal/copy/README.md) |
| [One changed cell](https://rule30.computer/#circuits?demo=growth&mode=bdot&t=1630) | See 232 vetoes before the last request succeeds. Remove the disturbance and the vetoes continue forever. | [Construction](../research/compass_bell/seven_dot/README.md) |
| [Travelling patch](https://rule30.computer/#circuits?demo=growth&mode=bedge&t=280) | Follow the front through eight periods. It moves fifteen cells west every seventy ticks. | [Construction](../research/compass_bell/seven_edge/README.md) |
| [Two disturbances](https://rule30.computer/#circuits?demo=growth&mode=bcollide&t=3549) | Two signals together arrive later than either would alone. | [Construction](../research/compass_bell/seven_socket/README.md) |
| [Physical XOR](https://rule30.computer/#circuits?demo=growth&mode=bcut&t=1912) | A scheduled closing stripe admits both single arrivals and blocks the late one. | [Construction](../research/compass_bell/seven_socket/README.md) |

| Try an experiment | Watch for |
| --- | --- |
| [Queue relays](https://rule30.computer/#circuits?demo=growth&mode=qcanal&t=1529) | A new bit controls a packet. Each relay adds 129 ticks. |
| [Two-input guard](https://rule30.computer/#circuits?demo=growth&mode=qnor&t=1800) | Two low inputs release a signal after earlier writes. |
| [False alarm](https://rule30.computer/#circuits?demo=growth&mode=qrearm&word=0&t=1296) | A periodic receiver fires even though the source tape emptied. |
| [Bell growth](https://rule30.computer/#circuits?demo=growth&mode=bgrow&t=4301) | A generated head at command 28 triggers a second alarm 29 ticks later. |
| [14-phase loop](https://rule30.computer/#circuits?demo=growth&mode=sparse&word=01000000001000&t=156129) | The source keeps rewriting and the detector stays silent forever. |
| [Queue Twin](https://rule30.computer/#circuits?demo=growth&mode=qtwin&t=1560) | Either of two surviving letters can cause a fresh write. |
| [Queue Switch](https://rule30.computer/#circuits?demo=growth&mode=qswitch&t=12) | One changed tap reverses the verdict on a separate copy. |
| [Crest Relay](https://rule30.computer/#circuits?demo=growth&mode=brelay&t=2024) | Site 12 shows the inverted head 18 ticks before the fixed report. |
| [Compare records](https://rule30.computer/#circuits?demo=growth&mode=batch&t=14896) | Two matching ones reset the register before a later mismatch. |
| [Race two counters](https://rule30.computer/#circuits?demo=growth&mode=shutter&t=886) | Site zero goes high on both branches. The third reading distinguishes them. |

## From a stored value to a new decision

| Experiment | What to watch | Proof |
| --- | --- | --- |
| [Append a zero](https://rule30.computer/#circuits?demo=growth&mode=tagqueue&word=10&state=1&t=65792) | After a one is removed the saved strip returns. The old zero stays ahead of the new one. | [Queue](../research/compass_queue/overview/README.md) |
| [When a pulse counts](https://rule30.computer/#circuits?demo=growth&mode=tagmark&word=001&t=4704) | Switch between 001 and 000 at tick 4,704. The same pulse reports a marked step on only one input. | [Ring](../research/compass/ring/README.md) |
| [Walk through pairs](https://rule30.computer/#circuits?demo=growth&mode=walk&t=144) | A returning bit selects which of two amounts changes. | [Walk](../research/watch_head/walk/README.md) |
| [Find the first free slot](https://rule30.computer/#circuits?demo=growth&mode=slots&t=143) | Reserve slot two in advance. The first scan agrees but the next chooses slot three. | [Allocation](../research/watch_head/slots/README.md) |
| [Read a release](https://rule30.computer/#circuits?demo=growth&mode=reclaim&t=141) | The read at site 167 sees the freed slot and stops the scan. | [Reuse](../research/watch_head/refund/README.md) |
| [Change a distant bit](https://rule30.computer/#circuits?demo=growth&mode=tide&word=1/1101&t=67) | The first pulse at site zero changes its date and the word changes its width. | [Width and growth](../research/general/tide/README.md) |
| [A gate every 14 ticks](https://rule30.computer/#circuits?demo=growth&mode=threegate&t=1330) | Switch the input at site 257. The first 94 answers match. | [Stored operands](../research/general/port_write/README.md) |
| [Repeat the comparison](https://rule30.computer/#circuits?demo=growth&mode=equity&t=3912) | Change the gain command. The same test sees either 2/2 or 3/2. | [Changed amounts](../research/watch_head/equity/README.md) |
| [A write directs a scan](https://rule30.computer/#circuits?demo=growth&mode=sweepread&t=33312) | The first result decides whether the fourth scan ends at 3 or 6. | [Sweep](../research/compass/sweep/README.md) |
| [Divide and test](https://rule30.computer/#circuits?demo=growth&mode=tritloop&t=12512) | Compare 0/2 and 2/2 at site 12,485. | [Ternary counter](../research/compass/trit/README.md) |
| [Keep both balances](https://rule30.computer/#circuits?demo=growth&mode=renew&t=2089) | U and V reach 260 together. Switch the first increment and the final pair changes from 11 to 00. | [Eight-tick updates](../research/watch_head/renew/README.md) |
| [Compare twice](https://rule30.computer/#circuits?demo=growth&mode=balances&t=1503) | Lower U or V and compare the new values. | [Two comparisons](../research/watch_head/cascade/README.md) |
| [Follow a write](https://rule30.computer/#circuits?demo=growth&mode=gray&t=224) | A new digit of X selects the next digit of Y. | [Gray code](../research/compass/gray/README.md) |
| [Recover both records](https://rule30.computer/#circuits?demo=growth&mode=deck&t=220) | The first probe after a reset retrieves the skipped bit. | [Two probes](../research/quick_library/pulse_deck/README.md) |
| [Read one moving cell](https://rule30.computer/#circuits?demo=growth&mode=listen&t=12) | An external decoder rules out words as the receiver changes. | [Moving trace](../research/general/ray_listen/README.md) |

## Feedback and stored bits

| Try the other circuits | What the run establishes |
| --- | --- |
| [Two alternating records](https://rule30.computer/#circuits?demo=growth&mode=twowrites&t=64) | The accumulator reads the bit changed on the preceding sweep. |
| [A computed destination](https://rule30.computer/#circuits?demo=growth&mode=routed&t=2063) | A NAND selects the write. A second sweep reads it and restores the records. |
| [A traveling pulse](https://rule30.computer/#circuits?demo=growth&mode=glider&t=396) | A computed enable controls every record on a tape. |
| [Neighboring records](https://rule30.computer/#circuits?demo=growth&mode=seam&t=595) | A changed command determines a write in another record. |
| [Signed counter](https://rule30.computer/#circuits?demo=growth&mode=duplex&t=930) | The same eleven sites detect zero in either direction. |
| [Eight instructions](https://rule30.computer/#circuits?demo=growth&mode=quadops&t=4352) | A stationary gate reads the flag and the changing word every 272 ticks. |
| [Forty locations](https://rule30.computer/#circuits?demo=growth&mode=quadlag&flip=1&t=15232) | Choose one site to clear. Its index determines the first changed read. |
| [One stored bit](https://rule30.computer/#circuits?demo=growth&mode=quadrecall&t=3816) | Twelve intervening reads leave an earlier result recoverable. |
| [Two records](https://rule30.computer/#circuits?demo=growth&mode=quadpair&t=18504) | The pair supplies five gates after two resets. |
| [NAND by speed](https://rule30.computer/#circuits?demo=growth&mode=speednand&t=630) | The countdown determines the bit for the next stage. |
| [Wait for NAND](https://rule30.computer/#circuits?demo=growth&mode=cues&t=4) | The four inputs have four different delays. |
| [A NOR loop](https://rule30.computer/#circuits?demo=growth&mode=sampler&t=108) | A [stationary register](../research/quick/sample/README.md) samples site 10 every 54 ticks. The first two operands are independent. |
| [Send a bit home](https://rule30.computer/#circuits?demo=growth&mode=journey&t=15900) | A [sequence of trips](../research/compass/trip/README.md) returns its result to site 149. |
| [Lasting influence](https://rule30.computer/#circuits?demo=growth&mode=lasting&t=234) | Every twelve samples contain a [copy and a complement](../research/compass/phase/README.md) of one initial bit. |

| Result | Try it in the simulator | Construction and proof |
| --- | --- | --- |
| Every gate can report true at tick 52 or stay silent forever. | [Try NAND](https://rule30.computer/#circuits?demo=growth&mode=watchgate&t=52) | [Gate proof](../Rule30/WatchedGates.lean) |
| A NAND of four cells chooses a left or right path. Both supply a return bit. | [Choose a direction](https://rule30.computer/#circuits?demo=growth&mode=fork&t=44) | [Branches](../research/general/fork_loop/README.md) |
| Each NAND selects both operands of the next gate. A separate loop visits all four codes. | [Change the choices](https://rule30.computer/#circuits?demo=growth&mode=echo&t=150) | [Two writes](../research/general/echo_archive/README.md) and [pair program](../research/general/echo_path/README.md) |
| One nonlinear gate sets both fresh cells while old triples compute in parallel. The new pairs alternate. | [Follow both copies](https://rule30.computer/#circuits?demo=growth&mode=couple&t=468) | [Growing array](../research/general/coupled_read/README.md) |
| A register selects a bit from the remaining program. Its answer moves the boundary by 224, 228 or 232 digits. | [Track the boundary](https://rule30.computer/#circuits?demo=growth&mode=boundary&t=314) | [Moving commands](../research/general/packet_diagonal/README.md) |
| A second sweep uses the entire first vector. A third restores the input. All three repeat. | [Inspect one slot](https://rule30.computer/#circuits?demo=growth&mode=sweeps&t=491) | [Three masks](../research/general/nand_sweeps/README.md) |
| An incoming NAND bit and an independent program bit steer two writes on each destination. | [Two selectors](https://rule30.computer/#circuits?demo=growth&mode=dual&t=475) | [Two-pass tape](../research/general/dual_tape/README.md) |
| A selector changes which of two visits carries a late write. | [Early or late](https://rule30.computer/#circuits?demo=growth&mode=wave&t=65) | [Two controls](../research/general/wave_tape/README.md) · [Copies at new addresses](../research/general/wave_archive/README.md) |
| A signal passes back through its starting site and reaches a stationary alarm. | [Watch the return](https://rule30.computer/#circuits?demo=growth&mode=trip&t=120) | [Round trip](../research/general/round_trip/README.md) · [Repeated trips](../research/general/return_loops/README.md) |
| An adapter turns a comparison on a running source into a fixed alarm. The capture time is supplied. | [Find a pair](https://rule30.computer/#circuits?demo=growth&mode=capture&t=19266) | [Stationary capture](../research/general/capture/README.md) |

## Controllers and detectors

| Construction | What works |
| --- | --- |
| [A written bit controls the reset](../research/motor/loop/README.md) | [Watch the write](https://rule30.computer/#circuits?demo=growth&mode=writeback&word=10&t=22), [check the reset](https://rule30.computer/#circuits?demo=growth&mode=writeback&word=10&t=44) or [follow the first report](https://rule30.computer/#circuits?demo=growth&mode=writeback&word=10&t=351). |
| [Two previous operands](../research/watch/dual/README.md) | [Recover Q and R](https://rule30.computer/#circuits?demo=growth&mode=dualread&t=5700), [combine Q with a third bit](https://rule30.computer/#circuits?demo=growth&mode=third&t=5800) or [test each saved bit](https://rule30.computer/#circuits?demo=growth&mode=drive&t=5600). |
| [Two selectable banks](../research/watch/banks/README.md) | [Hand the selector to NAND](https://rule30.computer/#circuits?demo=growth&mode=bankroute&t=6090), [test both stored values](https://rule30.computer/#circuits?demo=growth&mode=bankpoll&t=45) or [change the selected site](https://rule30.computer/#circuits?demo=growth&mode=bankflip&flip=1&t=45). |
| [A fresh input to AND](../research/quad/station/README.md) | [Trace site 26 into the fixed detector](https://rule30.computer/#circuits?demo=growth&mode=quad&t=1088). The last occupied site was initially 21. |
| [NOR selection](../research/general/radial_mux/README.md) | [Choose between two stored bits](https://rule30.computer/#circuits?demo=growth&mode=radial&t=346) and pass the answer to a new NOR. |
| [Timed read](../research/quick/priority/README.md) | [Select a round](https://rule30.computer/#circuits?demo=growth&mode=timed&t=339) for a single report with no false alarms. |
| [Conditional switch](../research/general/switch_chain/README.md) | [Change a second write](https://rule30.computer/#circuits?demo=growth&mode=switch&t=12) to redirect later addresses. |
| [Delayed reuse](../research/general/mini_contact/README.md) | [Follow a result across 642 links](https://rule30.computer/#circuits?demo=growth&mode=contact&t=17968) to another write on the same moving path. |
| [Three recurring bits](../research/general/dyadic_chain/README.md) | [Trace eight different states](https://rule30.computer/#circuits?demo=growth&mode=ripple&t=512) at 256-tick intervals. |
| [Nine-bit coverage](../research/general/transitivity/README.md) | [Choose any nine-bit word](https://rule30.computer/#circuits?demo=growth&mode=transit&t=1345). The same orbit shows all 512 words by tick 1,685. |
| [Reading after a clear](../research/watch/store/README.md) | [Inspect 16 simultaneous gate answers](https://rule30.computer/#circuits?demo=growth&mode=recall&t=300). [Flip site 70](https://rule30.computer/#circuits?demo=growth&mode=recall&flip=1&t=700) in a separate run to turn an AND report into permanent silence. |
| [Command stream](../research/watch/program/README.md) | [Choose a gate by the number of passes](https://rule30.computer/#circuits?demo=growth&mode=select&t=100) or [mix NAND, clear and test](https://rule30.computer/#circuits?demo=growth&mode=storecmd&t=600). |
| [Short write cycle](../research/general/mini/README.md) | [Write a stored target every 28 ticks](https://rule30.computer/#circuits?demo=growth&mode=mini&t=140). Each actual result feeds the next gate. The same fixed tails supply new records forever. |
| [Stored targets](../research/general/packet_target/README.md) | [Choose a finite program](https://rule30.computer/#circuits?demo=growth&mode=target&t=332) or [repeat a record cycle](https://rule30.computer/#circuits?demo=growth&mode=supply&t=330). The [cyclic proof](../research/general/packet_supply/README.md) allows the left period to depend on the cycle. |
| [Stationary clock](../research/quick/clock/README.md) | [Feed a gate to NAND](https://rule30.computer/#circuits?demo=growth&mode=gate8&t=64) or [run two NANDs](https://rule30.computer/#circuits?demo=growth&mode=chain8&t=31). The clock guarantees a [physical data transfer](../research/quick/activity/README.md) in [every 17 rounds](https://rule30.computer/#circuits?demo=growth&mode=quick&t=132). |
| [Two clock stations](../research/quick/choice/README.md) | [A gate selects which station will signal forever](https://rule30.computer/#circuits?demo=growth&mode=beacon&t=63). The other is silent even during startup. |
| [Decisions and arithmetic](../research/general/sensor_synth/README.md) | [Program eight branch decisions](https://rule30.computer/#circuits?demo=growth&mode=schedule&t=2617) or [compute a delayed half-adder and recover both inputs](https://rule30.computer/#circuits?demo=growth&mode=adder&t=23878). |
| [Four-state control](../research/general/live_feedback/README.md) | [Program any of 256 transitions](https://rule30.computer/#circuits?demo=growth&mode=live&t=155). The first selected read determines the second address. |
| [Two visits to one target](../research/general/twin_nand/README.md) | [Pass each write to the next NAND](https://rule30.computer/#circuits?demo=growth&mode=twin&t=1165). After the finite program the running bit keeps inverting. |
| [Traveling gate](../research/general/traveling_nand/README.md) | [See a new destination every 390 ticks](https://rule30.computer/#circuits?demo=growth&mode=front&t=1990). All earlier ticks matched the background there and farther left. |

## Sweeps, commands and arithmetic

| Result | Try it in the simulator | Construction and proof |
| --- | --- | --- |
| The last X write selects the next Y write. A readout then uses just that Y cell. | [Trace four rounds](https://rule30.computer/#circuits?demo=storage&mode=banks&t=8192) | [Two banks](../research/two/banks/README.md) |
| Each output controls a change to the next independently loaded pair, for a tape of any finite length. | [Follow five pairs](https://rule30.computer/#circuits?demo=storage&mode=tape&t=56) | [Routed tape](../research/general/routed_tape/README.md) · [Simultaneous storage](../research/general/bank_snapshots/README.md) |
| Two vectors have `k` joint ones. A fixed station receives `data[k]` from an independent array. | [Count to an address](https://rule30.computer/#circuits?demo=storage&mode=dot&t=53146) | [Timing and lookup](../research/collision/dot/README.md) |
| Any three-state automaton can drive an eight-cell detector. Acceptance causes a signal every 17 ticks forever. Rejection leaves it silent at every tick. | [Watch the alarm](https://rule30.computer/#circuits?demo=storage&mode=alarm&t=885) | [Stationary detector](../research/general/trit_latch/README.md) |
| A signal travels for 1,293 ticks to a second register. More signals follow every 52 ticks. The receiver combines each bit with its old value. | [Receive an XOR](https://rule30.computer/#circuits?demo=storage&mode=flow&t=4482) | [Recurrent write](../research/general/recurrent/README.md) |
| One command changes in a diagnostic copy. It returns on the next pass with every other command intact. | [Compare the two runs](https://rule30.computer/#circuits?demo=storage&mode=store&word=11111%2F2&flip=1&t=8198) | [NAND store](../research/general/nand_store/README.md) · [Lean](../Rule30/NandRewrite.lean) |
| A compiler places constants and copies of the inputs in one row. One cell reports the formula's value at a predetermined tick. | [Step through the five-state switch](https://rule30.computer/#circuits?demo=programs&mode=five&word=B&t=1028) | [Formula compiler](../research/general/five_pulse/README.md) · [Lean](../Rule30/FiveFormula.lean) |
| One changed cell on a repeating background starts an unbounded counter. Each digit controls a carry and is revisited infinitely often. | [Follow the first eight launches](https://rule30.computer/#circuits?demo=programs&mode=digits&word=8&t=3072) | [Counter](../research/general/ruler/README.md) · [Lean](../Rule30/RulerCarry.lean) |
| A 43-bit program returns intact every 2,048 ticks. The second gate can read a value the first gate wrote a round earlier. | [Run two linked gates](https://rule30.computer/#circuits?demo=programs&mode=paired&word=88&state=24&t=4096) | [512 programs](../research/general/programmable/README.md) · [Lean](../Rule30/Programmable.lean) |
| A computed bit chooses between three and four writes. The next stage reads the result and makes the next choice, indefinitely. | [Trace four decisions](https://rule30.computer/#circuits?demo=programs&mode=chain&word=01&t=157) | [Selector chain](../research/general/chain/README.md) · [Lean](../Rule30/Crossing/Infinite.lean) |
| A repeating program uses its last result to choose a polynomial zero test. Its operands are fixed at initialization. | [Loop a branch program](https://rule30.computer/#circuits?demo=programs&mode=branch&word=XH&t=12360) | [Branching](../research/general/branches/README.md) · [Lean](../Rule30/BranchLoop.lean) |
| A scheduled read of site zero tests any integer polynomial on sign words. | [Check a product](https://rule30.computer/#circuits?demo=programs&mode=product&word=%2B--&t=294564) | [Arithmetic](../research/general/polynomials/README.md) · [Lean](../Rule30/Polynomial.lean) |

A second [formula compiler](../research/general/seven/README.md) gives an elementary upper bound on
runtime. [Its answer reappears](https://rule30.computer/#circuits?demo=storage&mode=seven&word=11&t=6720) every 112 ticks, moving 49 sites left each
time. A [signed register](../research/general/phase_memory/README.md) represents every integer. It
advances by one every 384 ticks and can [cross zero](https://rule30.computer/#circuits?demo=storage&mode=signed&word=-3&t=1152).

## More circuits to try

| Explore | Try |
| --- | --- |
| [NAND queue](https://rule30.computer/#circuits) | [Three-bit queue](https://rule30.computer/#circuits?n=3) · [Flip one write](https://rule30.computer/#circuits?n=2&bits=111&flip=1&t=576) |
| [One-bit loop](https://rule30.computer/#circuits?demo=loop) | [Select, write and reread](https://rule30.computer/#circuits?demo=loop&bits=001&t=8) |
| [Moving register](https://rule30.computer/#circuits?demo=moving) | [Toffoli gate](https://rule30.computer/#circuits?demo=moving&mode=toffoli&bits=110) |
| [Packet machines](https://rule30.computer/#circuits?demo=packets) | [Program a three-state machine](https://rule30.computer/#circuits?demo=packets&machine=trit) |
| [Signed counter](https://rule30.computer/#circuits?demo=weighted) | [Test equal counts](https://rule30.computer/#circuits?demo=weighted&mode=square&word=%2B%2B--) · [Clocked NAND](https://rule30.computer/#circuits?demo=weighted&mode=phase&word=NAB&state=1&t=660) |
| [Gate memory](https://rule30.computer/#circuits?demo=wake) | [Inspect five stored bits](https://rule30.computer/#circuits?demo=wake&bits=1101&k=2&t=1102) |
| [Clock control](https://rule30.computer/#circuits?demo=clocks) | [Test and continue](https://rule30.computer/#circuits?demo=clocks&mode=zero&word=%2B%2B&t=3552) · [Flip a memory bit](https://rule30.computer/#circuits?demo=clocks&mode=memory&flip=1&t=2688) |
| [Readback](https://rule30.computer/#circuits?demo=storage&mode=store) | [Two stored bits](https://rule30.computer/#circuits?demo=storage&mode=reread&word=3&state=1&t=9221) · [Returning pair](https://rule30.computer/#circuits?demo=storage&mode=bank&word=10&flip=1&t=32) · [Four-cell actions](https://rule30.computer/#circuits?demo=storage&mode=actions&state=5&t=271666) |
| [Addressing](../research/general/selective/README.md) | [16 gates choose an address](https://rule30.computer/#circuits?demo=storage&mode=address&t=16384) · [Register handoff](https://rule30.computer/#circuits?demo=storage&mode=send&t=31) |
| [NOR circuits](../research/general/nor_handoff/README.md) | [Read a write twice](https://rule30.computer/#circuits?demo=storage&mode=nor&t=4038) · [Select a command](https://rule30.computer/#circuits?demo=storage&mode=choice&t=2152) · [Redirect the next pair](https://rule30.computer/#circuits?demo=storage&mode=relay&t=819) |
| [Array lookup](../research/collision/memory/README.md) | [Find a shared bit](https://rule30.computer/#circuits?demo=storage&mode=collision&t=996) · [Select data at the first match](https://rule30.computer/#circuits?demo=storage&mode=match&t=2590) |
| [Arithmetic](../research/general/coupled/README.md) | [4,096 two-register instructions](https://rule30.computer/#circuits?demo=storage&mode=coupled&t=3072) · [Eight-cell sequencer](https://rule30.computer/#circuits?demo=storage&mode=sequence&t=6) |
| [Growing registers](../research/general/tapped/README.md) | [A zero branch at every depth](https://rule30.computer/#circuits?demo=storage&mode=scale&t=384) · [Three simultaneous copies](https://rule30.computer/#circuits?demo=storage&mode=archive&t=68) |
| [Control of stored pairs](../research/general/rewritten_tape/README.md) | [Write twice](https://rule30.computer/#circuits?demo=growth&mode=twice&t=43) · [Route a NAND](https://rule30.computer/#circuits?demo=growth&mode=dispatch&t=160) · [Overlap three banks](https://rule30.computer/#circuits?demo=growth&mode=rotor&t=8190) |
| [Growing edges](../research/general/growing_word/README.md) | [Choose a block with any gate](https://rule30.computer/#circuits?demo=growth&mode=edge&t=22) · [Turn a signal at one switch](https://rule30.computer/#circuits?demo=growth&mode=marker&flip=1&t=13500) |
| [Stationary readouts](../research/general/polynomial_latch/README.md) | [Read a computed address](https://rule30.computer/#circuits?demo=growth&mode=tables&t=5604) · [Compare two signs](https://rule30.computer/#circuits?demo=growth&mode=balance&t=18873) |
| [Programs](https://rule30.computer/#circuits?demo=programs) | [Edit a four-input truth table](https://rule30.computer/#circuits?demo=programs&mode=lookup&word=6996&state=7&t=551890) · [Trace a returned write](https://rule30.computer/#circuits?demo=programs&mode=forward&flip=1&t=624) |

A flip is a diagnostic intervention. Compare it with the unedited run to see
whether a later read depends on the changed cell.
