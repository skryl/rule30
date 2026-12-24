# Rule 30 universality priorities, 24 December 2026

**Universality is open.** The [21 December handoff](december21.md)
left a candidate transfer from a zero test to the next count. The
[199-ray bridge](../../general/lamp_stop/CARRIER29_RIM_DUET_BRIDGE.md)
now proves that transfer. It can repeat one bank indefinitely with finite
control. The challenge is to reuse a decision while preserving access to a
growing store.

This review starts at [`ead65d228`](https://github.com/skryl/rule30/commit/ead65d228bc7db370bbe23bddef2f7bd60d19da8).
The priorities below rank the gaps in the simulation. Each proposed test
is a research target.

## Where to resume

Use `main` for integrated results. The [22:35 UTC draft](https://github.com/skryl/rule30/commit/003dedae0399a9242bc9b6cdff4a79d24bb22536)
on [the work branch](https://github.com/skryl/rule30/tree/wip/dec24-research)
preserves 26 changed files against `1e1e036b3`. Compare each draft
with its first parent. Its second parent keeps older checkpoints
available. Use main for anything since integrated. Drafts may lack
dependencies, fail checks or have stronger replacements. This snapshot
includes `WestEightLoop` for repeating commands, `WestEightEntry`
for remote collisions, `VoteEastRulerProgram` for dual scans and
`TapLineDualSegment` for a denser packet reader.

```sh
git fetch origin main wip/dec24-research
draft=origin/wip/dec24-research
git diff --stat "$draft^1" "$draft"
git log --oneline "$draft^1"..origin/main
```

Check the histories before bringing individual files into a clean
checkout. Work in this order.

1. **Use a returned bit to select the next write.** [Physical first returns](../../coupler/stripe_select/BANK_CASCADE.md)
   now extend through unboundedly many ranks on one finite-patch
   orbit. The first two [live transfers](../../coupler/stripe_select/BANK_RELAY.md)
   have explicit Boolean formulas. Farther along, the signals can
   invert in flight and launches can merge. The [command loader](../../coupler/stripe_select/BANK_DISPATCH.md)
   now sets any finite list of initial emissions and adds an unknown
   program result. A [recurring hold or toggle](../../coupler/stripe_select/BANK_RESPONSE.md)
   now reacts at every unprepared higher rank. Each operation acts
   again on its own answer. The observer still selects the start
   time and compares a growing lower field to find that return.
   In a [second reading of the same orbit](../../coupler/stripe_select/BANK_LATCH.md)
   every enabled write reuses its predecessor's value. Four nearby
   cells give the old bit and the operation at any settled rank,
   using a one-bit phase. Every lower bit can change a higher toggle.
   A separate [32-cell circuit](../../coupler/stripe_select/BANK_VOTE.md)
   now returns both a new operand and a new enable unmasked
   for the next round, using the same local decoder every 2,048
   ticks. Its third bit remains fixed. A [38-cell test](../../coupler/stripe_select/BANK_VOTE_CLOCK.md)
   recognizes exactly those turns on all eight inputs. On the high
   seed a [29-cell pattern](../../coupler/stripe_select/BANK_VOTE_DEPTH.md)
   now launches reads at unbounded depths. The preceding circuit
   output controls a write to the same moving slot. Arbitrarily
   deep slots undergo infinitely many physical toggles. A fixed
   inversion between visits can undo that change. Each result also
   [starts an infinite CNOT chain](../../coupler/stripe_select/BANK_VOTE_FLOW.md).
   Each new answer feeds the next gate. The previous source can
   reverse the next wait decision, and n initial bits can specify n
   timing choices. [Any finite group of visits](../../coupler/stripe_select/BANK_VOTE_FLOW_MERGE.md)
   can now join one physical chain forever. The merger can follow
   and precede arbitrary finite timing words. The same row repeats
   the experiment indefinitely. It does not yet join branches on
   distinct input rows. Native replay merged three visits 16,384
   ticks apart after 57,624 transfers each. [Two handoffs](../../coupler/stripe_select/BANK_VOTE_TRIPLE.md)
   now give a Toffoli target from three adjacent cells at the open
   tick. A recurring short scan restores both controls. The next
   depth launch reads the target directly when both are high and
   flips it back. On the first scan the target reduces to XOR of
   two initial bits. Seek nonlinear dependence end to end and link
   the new answer to a later independent operation.
   [A one-cell selector](../../coupler/stripe_select/BANK_VOTE_FORK.md)
   now chooses a depth-nine write or writes at unbounded depths
   at common launch times. A second bit can change the far answer
   and the next timing decision, leaving the near case unchanged.
   Each row keeps choosing the same branch. [A dynamic selector](../../coupler/stripe_select/BANK_VOTE_PIVOT.md)
   now alternates on a single row between depth 15 and deeper reads
   with no fixed ceiling. The bit written at depth 13 chooses the
   delay, controls the next scan and is reused directly at the
   next update. Over seventeen ticks the three literal inputs also
   implement a controlled two-bit increment. The long return still
   forces the alternation. [Two far results](../../coupler/stripe_select/BANK_VOTE_RISE.md)
   now choose another read on the same seed. At ticks 131,072,
   262,144, 524,288 and each subsequent doubling, the depth never
   decreases and advances at least every second visit. On an
   advancing step, the last two results, up to polarity, decide
   between the next slot and more distant ones. Tests of three inputs
   at one level leave later unbounded growth open. [One moving point](../../coupler/stripe_select/BANK_VOTE_TRACK.md)
   and flags from the clock now recognize the selected visits by
   local contact. A [passive shuttle](../../coupler/stripe_select/BANK_VOTE_BOUNCE.md)
   needs one flag on the original row and at most two across all
   allowed edits. Both bounds are sharp. Its moving heads can be
   arbitrarily far apart and the shuttle travels two sites per tick
   outside Rule 30. [Western program edits](../../coupler/stripe_select/BANK_VOTE_OFFSET.md)
   now have a proved limit. Any added high fixes the address at
   all sufficiently late doublings. Changing the offset gives only
   the corresponding phase of the original seed. Across **all** far
   clock matches, two inputs keeping unbounded reads have the same
   finite space-time patterns. A distinguishing alarm absent on an
   unbounded input must reach at least as far in the moving frame
   as every marker on the firing input. A [record tie](../../coupler/stripe_select/BANK_VOTE_STOP.md)
   now reports bounded depth exactly on every allowed western edit.
   It uses the external record token, orientation, flags and a pair
   of raw cells. Unbounded runs stay silent. A [second observer](../../coupler/stripe_select/BANK_VOTE_PAIR.md)
   can wait for each reply with just one probe in flight. It keeps
   the deeper clock class and signals once at the first tie. Its
   heads use unbounded separation and speed two. [One extra high](../../coupler/stripe_select/BANK_VOTE_LIMIT.md)
   can choose an arbitrarily late first alarm. On every bounded
   input the successive reports form a single arithmetic progression.
   [A physical write](../../coupler/stripe_select/BANK_VOTE_PAYLOAD.md)
   can become a marker and cause a tie at arbitrarily deep data
   slots. This signal still recovers the initial bit at the slot.
   [Arbitrary binary command lists](../../coupler/stripe_select/BANK_VOTE_SCRIPT.md)
   select the order of two distinct physical writes per bit. A
   single initial change can end the sequence with a tie while
   preserving all earlier commands. Without it the probes continue
   forever at unbounded depths. The schedule still depends on
   external comparisons. Both order and cutoff are preloaded.
   [Two independent literal inputs](../../coupler/stripe_select/BANK_VOTE_RELAY.md)
   now control alternating NAND and OR writes at arbitrary depth.
   They select a marker by XOR. The target and both inputs return
   every four pulses. The record report requires a known location.
   [A separate comparison](../../coupler/stripe_select/BANK_VOTE_SEEK.md)
   recognizes the 10 case without any supplied location. The
   schedule is fixed across all ranks. Extra finite data beyond
   a common guard leaves the answer unchanged. Neither detector
   establishes a halt for arbitrary computation.
   Try to make bounded access coincide with a real termination condition. [Any finite eastern word](../../coupler/stripe_select/BANK_VOTE_EAST.md)
   now survives every selected launch on an advancing trajectory.
   Its first clock period can depend on the input. On `00` and `01`
   the first replies agree, the next outputs differ, and the next
   addresses are 17 and 19. [The exact feedback theorem](../../coupler/stripe_select/BANK_VOTE_EAST_BIT.md)
   now shows that on `01` the CNOT reply selects the following
   address. The very same bit becomes the operand of the next
   CNOT. Every clock participates. The reply alternates, one
   branch visits unbounded depths and the other always reads depth
   19. [A growing chain on each eastern input](../../coupler/stripe_select/BANK_VOTE_EAST_BRIDGE.md)
   uses two previously delivered answers to select each new scan.
   Its gate output starts the next chain. The observer compares
   a growing interval. [A restricted family of launch times](../../coupler/stripe_select/BANK_VOTE_EAST_ROUTE.md)
   preserves the entire earlier selection history under all eight
   variations of a later decision. The proof of indefinite selection
   applies to the original western background. Extend it through
   repeated changes. [The first n handoffs](../../coupler/stripe_select/BANK_VOTE_EAST_STRIP.md)
   now have a common time bound at all sufficiently deep slots.
   [An arbitrary word of delivered answers](../../coupler/stripe_select/BANK_VOTE_EAST_INDEX.md)
   now selects the next address at 4S while preserving all prior
   choices. The first differing answer still identifies the first
   differing input bit. Seek a decision with genuine dependence
   on earlier generated data. [An increasing block of answers](../../coupler/stripe_select/BANK_VOTE_EAST_RELAY.md)
   now crosses each handoff by a reversible change of code. Two
   answers control the next two delays. [The same variable block](../../coupler/stripe_select/BANK_VOTE_EAST_CADENCE.md)
   can now survive arbitrarily many successive readings and
   control delays on every one. The next launch selects a
   payload by first difference. The word and number of readings
   are fixed at preparation. Try to write into the same store
   while keeping the earlier answers independently readable.
   [A single unedited orbit](../../coupler/stripe_select/BANK_VOTE_EAST_RULER.md)
   now generates every n-bit answer word and every n-bit timing
   word exactly once in every 2ⁿ rounds. Each word controls the
   next marker through a comparison with constant signs. The
   first mismatch is still fixed by the round number. Seek a
   way for stored program data to alter the order of addresses.
   [An entire block of scans](../../coupler/stripe_select/BANK_VOTE_EAST_RULER_BLOCK.md)
   now reads the same word in different reversible codes before
   selecting its marker. These blocks repeat forever across
   all words. The word width and block size fix the sampling
   schedule. [The remaining digits](../../coupler/stripe_select/BANK_VOTE_EAST_RULER_SUFFIX.md)
   survive the selected change as timing choices on the chain.
   Their first mismatch determines the next strictly deeper
   marker. Even a digit sharing the selected slot participates.
   The order still follows the binary counter. Try to change it
   with an independent stored input.
   [A literal timing program](../../coupler/stripe_select/BANK_VOTE_EAST_RULER_PROGRAM.md)
   now controls a chain before its variable word. Every command
   cell returns on each common launch. Every possible answer
   word is realized. The program can change physical waits and
   marker positions, though the rank order follows the counter.
   The eastern clock compares the full input.
   Find a way to use the value computed at the higher rank in the
   next lower operation, or move the whole controller forward. [Literal commands](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPin.md)
   reach arbitrarily high registers at first contact. Check that
   a later command can use the stored answer without precomputing
   a new installation for it.
2. **Use a preserved count at a later switch.** A [physical gate](../../bobbin/relay/TWIN_GATED_PARITY.md)
   decides whether the checkerboard is repaired. The [two inputs](../../bobbin/relay/TWIN_GATED_PARITY_RETURN.md)
   remain recoverable from a growing word after a debit, a second
   read and a parity test. A [cursor reading fourteen sites](../../bobbin/relay/TWIN_GATED_PARITY_HEAD.md)
   finds the first result without a clock and predicts the next switch
   from that result alone. A [second physical test](../../bobbin/relay/TWIN_GATED_PARITY_BANK.md)
   now uses two low digits of the changed count to choose a hold or
   flip after repair. [Every digit](../../bobbin/relay/TWIN_GATED_PARITY_WRITE.md)
   can now drive a local hold or toggle. Two unequal results at the
   same width have equal old targets and opposite new bits at a
   common delay after their respective alerts. A [five-cell search](../../bobbin/relay/TWIN_GATED_PARITY_SWEEP.md)
   now finds the least set digit after a payment without knowing
   the count or address. [Two local probes](../../bobbin/relay/TWIN_GATED_PARITY_SWEEP_MARK.md)
   can now test the updated count for zero or equality. A physical
   marker sets the width. [An extra digit](../../bobbin/relay/TWIN_GATED_PARITY_SWEEP_JOIN.md)
   now lets two fully independent probes recognize the same tests.
   Any positive meeting is enough. Neither probe observes the other
   even on contact. [The primary path](../../bobbin/relay/TWIN_GATED_PARITY_SWEEP_GATE.md)
   now reaches one of two lists of literal OR or NOR instructions
   precisely on zero. On a positive result changing the lists never
   changes the selected responses. Coincidental matches are possible.
   Each slot still has separate operands. A [different layout](../../bobbin/relay/TWIN_GATED_PARITY_WAVE.md)
   now feeds the actual nonzero bit into any finite list of OR or
   NOR gates. Each result supplies the next input one tick later.
   The final answer repeats every four ticks. The input bound and
   gate count are fixed at launch. If the answer differs from
   the periodic background, [one launch](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE.md)
   produces registers of every width. Once the selected lanes
   settle, sampling every fourth tick visits all n-bit states
   exactly once per cycle. The order need not be ordinary binary
   order. [A controlled write](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_WRITE.md)
   on every higher bit depends on all lower bits at one common
   phase for that target. The third target in the compact replay
   uses first AND NOT second. That table was observed at tick
   3,438,567. The all-ranks dependence is proved in Lean.
   [Every pair of lower bits](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_WRITE_FACE.md)
   yields a Toffoli table with this target at eight visits. Their
   positions and polarities are fixed across the visits. Other
   cells can vary. [An eastbound path](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_WIRE.md)
   can now reach arbitrarily distant register taps.
   For a source and a higher tap of the same spatial parity, one
   changed initial cell reverses the source and the new target
   while retaining the old target and its guard. Distinct paths
   can share that initial cell. Seek independent simultaneous
   inputs. [Two neighboring lines](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_WIRE_BUS.md)
   now carry outputs to later controls with an intervening XOR
   correction. Any finite group of settled taps works. A larger
   group can require a later start. Look for a single continuing
   line with new operations and accessible operands. [Recurring NOR gates](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_NOR.md)
   now operate within eight cells of every settled tap. All four
   inputs occur on the same orbit, with at most one fixed polarity
   correction. Every third tap gives disjoint gate regions. The
   gates still receive the values generated by this orbit. [Any finite
   word can now be loaded](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT.md)
   alongside a live comparison at the next tap. All combinations
   stay distinct at every common future tick. The loader prepares
   the first nonlinear control. [A fresh AND result](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX.md)
   now develops 3, 7 or 12 cells beyond the loaded arithmetic tap.
   It combines a lower bit with the live debit, up to fixed
   polarities. This output region starts identical across the
   lower-word choices. [At each width](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN.md)
   any chosen lower bit and the live debit can produce a literal
   AND. Three neighboring lanes reset while the answer runs a
   finite list of unary operations at three ticks per command.
   The choices are preloaded. [A return to the growing register](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN.md)
   now preserves the computed accumulator indefinitely. Both
   its tap and a separate NOR reproduce it every period. Use
   that value to control further independent storage.
   The cursor observes Rule 30 without changing it.

   **Pursue the [west-moving six-input gate](../../bobbin/relay/TWIN_GATED_WEST_EIGHT.md).**
   It fires every eight ticks on unrestricted eastern data.
   It directly reuses its previous output and the entire growing
   eastern word is injective. Each six successive visits include
   one sensitive to the returned bit. A single change 1,024 cells
   away later reaches that input with the other five unchanged.
   The analogous example at 65,536 cells is numerical. Seek
   rigorous unbounded influence, then independent control of a
   later operation while preserving access to the remaining word.
   [Ten selectable commands](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_COMMAND.md)
   can precede the free feedback. They use an independently
   prepared western patch on the same period-65 background.
   Command polarity changes the output contact alone. The
   entire instruction history of a known length stays recoverable
   from the growing eastern word, along with every launch bit.
   [A stored polarity](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_COMMAND_RETURN.md)
   now joins a second input initially 1,024 sites east. A half
   adder produces both sum and carry at tick 5,715. A third
   command can complement the carry. The ordinary gate at tick
   5,728 uses the modified carry and the second input together.
   [Any fixed cycle](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_LOOP.md)
   of the ten commands can now run forever on a periodic west
   independent of its input. The entire eastern word gains nine
   bits each turn, retaining the input and every instruction.
   The period can depend on the cycle. The order of operations
   is preset. [A half adder across a blank gap](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_ENTRY.md)
   admits any operand distance of the form 16n. At tick 8n the
   same row can select sum or carry, or start an arbitrary finite
   program. The western initial patch encodes n. A moving pair
   of cells marks first contact. Find a common receiver and make
   the first result choose how to process the next operand.
3. **Move the alarm away from the terminal meeting.** [Two probes](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md)
   recognize two-counter termination exactly. Their observations
   are [reproducible by two rigid motions](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_FIELD.md).
   A [nonhalting Rule 30 run](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
   copies any fixed neighborhood of the final pin. Look beyond
   the periodic region or change the physical encoding.

The [three-pin query](../../coupler/stripe_bank/QUERY.md) now compares
a request with a physical signal, keeps or clears the stored bit and
restores every lower tap. On a match, one pin changes later writes in
[every five-ray band](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow.md).
A [program now supplies both bits](../../coupler/stripe_select/FILTER.md).
For any positive width one instruction gives a result sensitive to
every lower bit and both program inputs. An input that survives the
comparison forces arbitrarily many simultaneous periodic writes.
Try to turn one of those writes into a fresh request.
A [nine-cell patch](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout.md)
now supplies arbitrarily many simultaneous periodic copies of one
input. A [seven-cell gate](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic.md)
now copies **(NOT A) AND B** to arbitrarily many receivers. Thirteen
explicit receivers write on the same tick even with arbitrary data
above the control bit. Try using the copies to drive separate memory
operations.

The [delayed record](../../coupler/stripe_select/MAILBOX.md) now
puts the seven-cell gate and a three-bit record on the same orbit.
One answer is copied while being updated and two subsequent cells
use the new bit. This sequence repeats on the same moving cells.
[A second layout](../../coupler/stripe_select/MAILBOX_SEND.md)
uses just the leading record bit. It sends the new value to a
chosen rank of the growing bank on the very tick of the thirteen
copies. Each higher rank makes a recurring hold or toggle choice
with one truth table on all four gate settings. The starting time
is common at that rank. Use a later record to change the operands.

A [priority receiver](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriority.md)
now reports the first occupied record on a single moving cell,
with no time limit or false alarm on empty input. It overwrites
an old bit and compares both values. Produce the record during
execution, or preserve a second unread record for a later visit.
[Linked slots](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLink.md)
already make four successive writes at one moving cell. The gap
before a later record chooses NOR, AND or a direct transfer. Try
to replace the prepared spacing by an earlier computed choice.
The [42-cell version](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturn.md)
returns every 4,096 ticks. Its C and D outputs control F on the
following pass. Extend this dependence beyond its four recurring
data cells. The western extension can be arbitrary.
A [39-cell start](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md)
makes records at strictly increasing depths. Two moving cells
detect the first marker and the next tick compares a generated
bit with an old value. This result began at preselected
epochs. At [the first depth](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUse.md)
the generated payload already chooses a hold or toggle on X.
That answer enters the next write on Y. The payload also chooses
the instant of this write. At [every generated depth](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRange.md)
one site performs two consecutive writes. The second uses the
first answer and a simultaneous comparison. The eight input
triples are proved over eight initial preparations at each
chosen marker. [The first answer now returns](../../bobbin/logic_return/DepthCarry.md)
at every sufficiently deep marker, with one common delay and
polarity at each depth. It controls a two-tick comparison and
toggle. The target feeds the next such operation, and the number
of repetitions is unbounded. The complete truth tables vary four
initial cells. Seek a way of using the changed target to decide
which record to read next.
[Two adjacent receivers](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTrace.md)
already see every finite word of hold or flip decisions on one
orbit, at selected offsets. These words run in counter order
under a reversible relabeling. A prescribed instruction still needs
a physical way to select and reuse the intended measurements.
[A 13-cell marker](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch.md)
now starts a scan on each positive occurrence at the moving edge.
A pair of cells locates the first record and both writes. Arbitrarily
many scans can be pending together. [The comparison](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.md)
now controls which record the next launch sees. At depth seven
it selects depth eight carrying the previous answer, or skips to
depth ten or farther. Both paths recur on the same row. Their
alternation is fixed. At any rank, one literal payload can change
the next address after a rank-dependent delay. [Every intervening
launch](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWait.md)
reads a shallower address. For any fixed waiting threshold the
launches that reach it are absent or form one periodic class.
[The crossing test](../../bobbin/logic_return/DepthCrossing.md)
now recognizes the first deeper read. A two-tick toggle predicts
an adjacent record and a zero answer exactly. All 16 local inputs
are attainable by varying four initial cells. The crossing detector
uses a separate survival flag for every active scan. Try to make
the new answer start a further operation on an unbounded run.
[An important restriction](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbit.md)
applies to halt signals tested in the same way at every launch.
All inputs with unbounded read delays share the same positive
events with finite witnesses. When delays are bounded, tests that
use a fixed number of bits past the marker become periodic. This
leaves an unknown bound on some inputs. Seek a way to retain the
history of a specific chain or to change the controller.
[All visited addresses](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlot.md)
are now classified. Either the scan visits the entire list of
generated depths or it visits an initial segment and one extra
depth outside the list. At each visited depth the comparisons
are constant or alternate. With two inputs at depths eight and
nine, their XOR determines whether the maximum depth is nine.
[One active scan](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerial.md)
now suffices for a different exact alarm. A clock, one moving
pair and a point at the largest read depth recognize precisely
when the set of addresses is bounded. A single changed input
can produce an arbitrarily late first alarm. At an accepted
contact [the earlier comparison ray](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPort.md)
keeps its bit for an alarm and flips it for a new record. A nearby
conditional write completes in two ticks. The observer still has
to follow the record point. No reduction from a universal program to this boundedness property is known.

[A computed comparison](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSend.md)
can also choose between a near read and a farther scan while
writing to a common far site on both branches. Arbitrarily many
following bits survive the transfer in their literal form. The
new target controls a second gate and then a third. Each reset
of the protected prefix recovers the old data. Seek a return
that retains the updated logical word.

[Arbitrary finite lists](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTape.md)
of conditional writes now use the previous output to enable the
next zero test on a fresh literal word. The list repeats on one
orbit. The number of tests and their widths are fixed at launch.
[A station on a 59-cell patch](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwing.md)
now alternates a comparison, writes a result and uses it to toggle
a second cell. Its next operation reads that changed cell exactly.
One mode counts modulo four. The other toggles only the high bit.
A test on 52 cells recognizes all operations in both modes. Seek a
carry that propagates beyond the two bits without new preparation.
[Three independent data bits](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNor.md)
now return together. One visit changes the middle bit, and the
next uses the changed value to toggle the last bit. Their combined
transition is affine. A [fourth bit](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMux.md)
now toggles according to one of two independent cells, selected
by the first. All four updated values return for the next pair
of operations. The selector alternates. Seek a link from the
newly written fourth bit to a continuing memory operation.
[The first depth test](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTap.md)
now uses exactly that returned bit. Equality to the selected
operand stops the read at the first position. A 61-cell initial
patch gives recurring XOR writes at unbounded depths. Seek a
new command selected by one of these writes.
[Two physical results](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLine.md)
now feed the following candidates. Where two marker depths are
adjacent the XOR output can serve both a second write and a third
address choice. Eight finite inputs show this at level one.
[One initial bit](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGap.md)
now switches a recurring XOR operation between depth 7 with
alternating operands and unbounded depths. A previous answer
returns as the command, but repeats the same initial choice.
[An alternating XOR answer](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpan.md)
selects a later read and enables a controlled equality gate on
the same visit. All sixteen inputs are independently available
on any chosen visit. Try to feed the new target back into future
selection. [Two ticks per packet](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipe.md)
now suffice to consume four encoded bits and preserve the entire
unread suffix. All four outputs feed both the next position and
the next sweep. [An alternating XOR](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweep.md)
now selects the inlet to that sweep and the address on each
visit. The entire packet stream has an exact inverse between
visits. [A distant selected XOR](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeek.md)
now starts a complete packet stream with no correction to its
initial data. The spacing grows exponentially with stream length.
[One earlier XOR](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWire.md)
now controls a remote Toffoli write. The very next tick uses
that changed target together with the result of a second XOR.
[A leading comparison](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelay.md)
can send that decision into an arbitrary finite stream of
independent writes. A literal X must be high and Y must agree
with a comparison bit. The preparation still spaces the marker
exponentially far away. [Two independent operands](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDual.md)
now generate the depth-six XOR at a common packet inlet.
When the first operand is high, the read goes to depth seven.
The remote comparison uses the low branch of that operand.
[An endless packet stream](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeed.md)
now keeps both operands and the equality bit intact on one finite
row. A third input can change every later answer. Arbitrarily
late launches from a live XOR support arbitrarily long prefixes
of the same operation. The stream alone is finite state.
[Independent four-bit records](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegment.md)
now take sixteen ticks each. Equality and a lock bit decide
whether to XOR the incoming answer into a target. The answer
then controls the next record. All unread data survive. An
arbitrary finite chain repeats with a large return delay.
Send the answer back to an earlier address.
Two consecutive single-cell advances are excluded by the column
identity. Seek a way past gaps without losing the next command.

Start with these integrated targets.

```sh
lake build Rule30.CouplerStripeSelectFilterCopy \
  Rule30.CouplerStripeSelectMailboxSendResult \
  Rule30.CouplerStripeSelectBankVoteForkResult \
  Rule30.BobbinLogicDepthCarryLocal \
  Rule30.CouplerStripeSelectBankLatchResult \
  Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicRead \
  Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveResult \
  Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldFalse
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_cascade \
  tests.python.coupler.test_coupler_stripe_select_filter \
  tests.python.coupler.test_coupler_stripe_select_mailbox_send
```

The full baseline Python discovery finished with 14,333 tests,
including 172 skips for optional replays. Subsequent groups have
separate regression and axiom checks. The complete Lean build
is still in progress.

The [joined paths lab](https://rule30.computer/#proof?lab=join)
shows four and eight different launches reaching a shared
handoff. A separate backward light cone checked the displayed
cells. The index has 2,332 proof links with 57 additions through
`2be01510b`. All 280 memory circuits passed replay on 4,668 rows.
Chromium passed the 64 gate cases and six viewport widths. The
new offline ZIP worked with and without WebAssembly and made no
network requests. The deployed scripts, index, styles and archive
matched `e2ed6df72`.

The [simultaneous copies lab](https://rule30.computer/#proof?lab=fanout)
compares a single input with 44 receivers and a two-input gate
with 13 receivers. The proof index now has 2,275 distinct links.
The 60 additions cover results through `4a73b919c`. Independent
forward evolution checked 3,788 receiver updates. Chromium passed
at six screen widths. The rebuilt ZIP ran with and without
WebAssembly and made no network requests. The deployed index,
lab code, styles and ZIP matched the build at `4401b9647`.

The [conditional memory lab](https://rule30.computer/#proof?lab=bank),
the proof index with 37 more verified results and the
[300-page book](https://rule30.computer/rule30-computer.pdf)
are now on main. The book includes ten new studies. The replay,
Chromium checks at six widths, offline ZIP with and without
WebAssembly, PDF and source archive checks passed. The guide's
links now follow the new page numbering. The deployed simulator,
index, ZIP, PDF and book source matched the local files.

**First priority.** A [chain of addressed writes](../../coupler/stripe_select/README.md)
now chooses P or Q, toggles both copies of the selected bit and
sends its new value as the next address. The operation chains for
any finite list on one ordinary Rule 30 orbit, with the entire
unread suffix restored in the literal encoding. This still consumes
a pair per step. Preserve access to one of the changed pairs through
a later choice, or generate a new pair without using an initially
reserved block. A [second signal](../../coupler/stripe_select/TRAIL.md)
now reaches the following pair even if the address is constant.
The previous first bit acts on a new Q one tick after its write.
A [four-tick return](../../coupler/stripe_select/RETURN.md) now
turns this bit into a physical address for a third write after
two constant commands. This works repeatedly in arbitrary finite
programs. It recovers a fixed-age record. Vary the age or find a
way to decide locally when to release it.
A [programmable receiver](../../coupler/stripe_select/GATES.md)
uses both signals to implement all sixteen two-input Boolean
functions on the same schedule. The answer now selects the next
destination. [A stored bit](../../coupler/stripe_select/LATCH.md)
now survives any finite number of address changes and repeated
reads. The first record of a physical write can be read after
each change and used to choose a later destination. There is
still only one such stored value, and each instruction takes
fresh space. Use a computed bit to decide when to release it or
arrange an unbounded supply of independently updated values.
[Two further schedules](../../coupler/stripe_select/CODE.md)
use a passive inverse on future tape. One gives one operation per
64 ticks. A longer schedule restores all previously changed
records and all generated addresses at every later boundary.
Having them visible on the row leaves the problem of selecting
a past result and using it again.

[A growing register](../../coupler/stripe_select/BANK.md) now
feeds changing operands to a reusable pair after a gate program.
The first destination depends on the computed result and on a
pulse sensitive to every lower input bit. The pair rearms on
dates determined by the lower data. Reversing the program result
reverses every write on these dates. Set, clear and hold recur
at every higher rank on the same orbit. The timed writes at any
one rank suffice for an external observer to recover the input
word. [Two transfers](../../coupler/stripe_select/BANK_RELAY.md)
now follow one another with live old operands. A pulse on ray 28
launches a,b,c on rays 30, 118 and 214124. The middle pair sends
NOT (a XOR b) on its first return. The upper pair emits
c XOR (a OR b) on its own first return. Both response times are
data-dependent. Every eight successive launches cover all eight
triples. Two launches can merge at the final receiver. Find a
way to preserve distinct instructions through the [higher ranks](../../coupler/stripe_select/BANK_CASCADE.md).
The register recurrence still sets the instruction order.

The [six-tick receiver](../../coupler/stripe_select/REARM.md)
now regenerates its initial operand pair forever after a compact
finite program. One mode alternates the selected operand. In the
other a fixed 21-cell word on the west-moving observation line
occurs exactly for high results. The loop still starts each
cycle with P = 1 and Q = 0. Replace one of these constants with
a new logical operand that preserves information from the past.

The [word register](../../coupler/stripe_bank/README.md)
takes two independent remote packets on zeros. The first high on
one ray announces a comparison. On the next tick the whole word
returns except for one controlled XOR target. The following gate
uses that result. A later recurrence restores the original word and
does the same computation again. Keep the changed word across a
second decision, ideally one whose outcome or operation depends on
the first. Every fixed eastern suffix has a finite period here.
A computation with growing memory needs to keep reaching farther
west in this frame or leave this family of rows.

The [two-tick processor](../../coupler/stripe_weft/README.md) and
[literal instructions](../../coupler/stripe_bank/PIN.md) both use
this result as a physical operand. The latter restore the entire
unread word at every boundary, with large gaps. A [single orbit](../../coupler/stripe_bank/LINK.md)
now delivers the last answer to the [rank loader](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md).
A [common target](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankShield.md)
now uses the loaded bit on the same schedule for both outcomes.
[Two live registers](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankRelay.md)
survive that update and jointly control one subsequent write on a
shared recurring schedule. Swapping the two remote counts leaves
the entire western preparation unchanged, but it still needs their
minimum. At a fixed rank, the [timing theorem](../../coupler/stripe_bank/WINDOW.md)
proves that this dependence is necessary for the current invariant.
The same study gives a two-input conditional storage operation on a
119-cell patch. A low first input erases the western copy of the
second at tick 45. A high input preserves it forever. With a fixed
high at 122, [the erased bit survives at 214,124](../../coupler/stripe_bank/FORK.md).
From tick 310,000 the first differing ray is 118 or 214,124 according
to the first input. Both return the raw second input on a common
32-tick schedule. [A third literal at 122](../../coupler/stripe_bank/GATE.md)
gives a recurring NAND when the first input is low. The second
input determines whether the third survives at 214,124, even as
the western prefix through 118 forgets the second. Different gate
answers select different operations at every higher rank.
A [two-stage relay](../../general/counter_branch/RELAY.md)
now proves two successive address decisions. The first two pins
form AND and a later stored third pin chooses a second address on
the high branch. A common receiver reads the selected answer,
performs a NOR write and recovers within 168 ticks under any
eastern continuation after the last candidate address. Every higher
rank retains evidence of the spacing. Seek a way to reuse the NOR
result for another address decision on the same run.
[Four independent inputs](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminal.md)
now select three physical register addresses in one layout.
A NOR at tick 3 selects a short path or lets an AND at tick 8
select between the longer paths. Those two raw results control
repeated operations at the registers. The gates initially compute
independently. A [later collision](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalCollision.md)
now reaches the second outlet at tick 60,488. The first packet
can replace or restore the AND result and use it again one tick
later. Find a repeatable way to load such a packet and recover
the continuation. A [second layout](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwin.md)
overwrites an independently computed NOR and restores every lower
ray by tick 7,056. The surviving bit selects permanent register
87,867 or 229,338. A [cyclic loader](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeat.md)
now revisits both addresses forever. In this case the address is
the first ray to change in a finite measurement window. The
program decides the order of visits in advance.
[A NOR result](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive.md)
now chooses the address on every visit. Opposite results give
opposite destinations indefinitely and a known phase recovers
the bit even while it changes. The clock still alternates hold
and complement. Use the value at the chosen address to decide
which pulse is sent next. [The combined row](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMerge.md)
now permits the remote command to modify a separately computed
NOR. The conjunction of both gate results at tick 2,544 survives
controller recovery and determines every later address from the
second visit onward. There is still only one persistent choice bit.
[The very same orbit](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTower.md)
has a strictly increasing sequence of active register positions,
starting with the computed bit. For every finite length there are
arbitrarily late chains of consecutive updates. Each receiver
serves as the next sender. These compare phases of one orbit and
intermediate cells may already differ. Find a common launch for
all lengths, then select an operation with stored data and use
its result again. [A complete sweep](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords.md)
now contains each finite register word exactly once. The lowest
bit can distinguish hold from invert in one tick at unboundedly
high ranks, with all other sampled registers held fixed. The
cells between registers can already differ. Test an isolated
pin change with the whole intervening suffix identical.
A different
[17-cell switch](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankFork.md)
already routes R, rewrites an independent S and feeds three results
to the same latch. All eight clear/invert programs occur, with the
initial latch determined by the program. The 16-tick return repeats
the same three instructions. A [two-input extension](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTripleFan.md)
now physically transmits nonlinear gate results to every higher
rank on four fixed rows. The rows are time shifts of one seed.
The [gate at 87,867](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTripleFanDirect.md)
uses eight fixed rows, one per assignment of three input phases,
to implement X = Z XOR (A AND B). The [subsequent writes](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTripleFanRelay.md)
on those same eight rows acquire dependence of degree three at
every higher register. The action there depends on X for a subset
of A,B chosen by a nonlinear test. The update times can be ordered.
An [ordered chain](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTripleFanChain.md)
now uses the receiver as the next sender on every adjacent link.
Changing a previous answer can change a later command. The
sensitive input conditions can still differ from link to link.
Seek a common run on which each link updates a usable operand
and chooses a new operation.
An [unbounded sequence of nonlinear writes](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankTrio.md)
now links consecutive triples on a single orbit. Each link compares
two stretches of that orbit, with a potentially different shift per
link. Prove that operations and logical data can be selected together
on a common schedule across independent initial states. [Transfers](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankRail.md)
between same-parity rays now carry a written bit eastward at maximum
speed. For each flight the mask comes entirely from the eastern side
of its departure point. A [shared route](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankCross.md)
now works on the same dates with the same mask for both sender
values and both old target values, with the other operands held
fixed. This still picks a single link. A [single literal](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankPhase.md)
at site 30 now gets copied to every higher rank of the same run.
Each finite prefix of the schedule repeats. A [fresh update at 118](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankPhaseArc.md)
can now launch within three ticks and reach a control at any higher
rank. The two rows are four ticks apart in moving coordinates.
At each initialized rank a
[one-tick control](../../coupler/stripe_bank/DEGREE.md) has full
Boolean degree in the current lower bits. This now holds at every
generated rank of one fixed orbit. All settled ranks perform
full-degree four-tick operations together. One phase of the
single-tick gates works at arbitrarily high ranks. Look for a
physical way to choose which operation the machine executes next.
The [literal three-bit table](../../../Rule30/CouplerStripeBankClockLaw.lean)
now applies from the moment of installation, including binary
increment every four ticks when the first tick is phase zero.

The [ten-cell controllers](../../coupler/stripe_quartet/README.md)
execute all four unary instructions at every generated clock rank.
Each instruction acts on the previous result, and their periods grow
without bound across ranks. Each fixed rank is ultimately periodic.
[One unguarded target](../../coupler/stripe_quartet/CARRY.md) now
distinguishes any two loaded words through their changes over one
period at a known relative start. A [single original input](../../coupler/stripe_quartet/SIGNAL.md)
can now select opposite memory operations at every higher rank.
Even the change sequence of the target identifies the input and its
address given the rank and relative time. The two runs can have
different addresses. A [shared phase encoding](../../coupler/stripe_bank/CLOCK.md)
fixes the addresses and times of the inspection windows for all
words and all ranks. It realizes each word as a different time
shift of the same orbit. The split inside a window can depend on
the pair. Seek a physical use of these different actions that
changes which operation runs next.

A [fixed comparison station](../../coupler/stripe_switch/README.md)
takes two sparse changes to a 980-cell periodic background. The
first `001000010` at sites −1910 through −1902 announces the result
of comparing the two unbounded addresses. One tick later site
−1902 itself gives the answer. [One changed cell](../../coupler/stripe_switch/TOWER.md)
also activates infinitely many disjoint controllers. The comparison
answer can be distinguished at any higher rank from one settled
period of target changes at any phase. A split at equal old
targets affects the next operation. Test whether this can start
a new count while retaining the earlier answer.
[Three physical ORs](../../coupler/stripe_switch/TRIPLE.md)
choose one of four commands on a common target and pass its answer
to a second memory. Both old target values occur each cycle.
The selected command is still fixed across cycles.
[A four-way arrival test](../../coupler/stripe_switch/ARRIVAL.md)
lets four independent senders each choose a count and an operand.
The minimum count determines which command acts on its own operand.
The first of eight 13-cell words at a fixed station supplies all
three local inputs. A [separate word](../../coupler/stripe_switch/REGISTER.md)
of any finite width can now be loaded independently of all four
counts. Twelve moving cells identify the winner and the next two
writes are fixed delays away. Every old distinction in the word
survives. The full return brings back the original data as well
as the operation. Make a later packet act on the changed word.

1. [Two short records](../../bobbin/logic_return/PrimeSwitchStripCompareDual.md)
   encode two arbitrary counts and select one of two payloads.
   [Two six-cell records](../../bobbin/logic_return/PrimeSwitchStripCompareDualPair.md)
   now feed the comparison into a Toffoli update. A
   [second comparison](../../bobbin/logic_return/PrimeSwitchStripCompareOrder.md)
   uses the previous answer as a physical input. Every stage restores
   the next receiver. Turn the one-pass program into a loop that can
   generate a new count or regenerate a record.
   The [physical adder](../../coupler/stripe_abacus/README.md)
   uses two digits of a sum for successive repairs. A
   [short pulse](../../coupler/stripe_forge/README.md) generates its
   moving operand. The [higher digits](../../coupler/stripe_bridge/README.md)
   each drive two writes. Two [literal inputs](../../coupler/stripe_valve/README.md)
   operate a repeating gate beside the growing region. The same
   future of any fixed number of these rays recurs at arbitrarily
   different spacings. Look for an interior route from a later
   operand to another write. A [two-bit switch](../../coupler/stripe_ignition/README.md)
   now selects between a bounded word and a growing interior with
   repeated commands. Find a way for later physical writes to choose
   the same operation again. A [comparison wake](../../bobbin/logic_return/PrimeSwitchStripCompareOrderWake.md)
   has repeated transfers at unbounded depths, measured across dates.
   A [comparison-loaded latch](../../bobbin/logic_return/PrimeSwitchStripCompareOrderLatch.md)
   counts modulo four every five ticks. The deep transfers differ
   even at equal latch phase. A [third digit](../../bobbin/logic_return/PrimeSwitchStripCompareOrderHigh.md)
   counts with the first two and can receive a bit from two positions
   farther east. A [one-bit transfer](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridge.md)
   delivers an answer through arbitrary distances to a new
   comparison station. A [first local marker](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeDeep.md)
   identifies the computed bit in flight, 17 ticks before a new
   controller uses it. Every station uses fresh prepared space.
   Send the high digit into a reusable receiver or make a distant
   write return to the low pair.
   The [two-lane relay](../../coupler/stripe_relay/README.md) sends both
   literal writes to the next slot through any number of empty
   receivers. A loaded slot uses the incoming comparison and masks
   the fastest path onward. With [different western preparation](../../coupler/stripe_splice/README.md)
   the loaded slot now sends a computed bit into a second countdown.
   Only one remote cell has to change to choose either exit.
   A [waiting receiver](../../coupler/stripe_dock/README.md) now
   removes the need to know the contact date. A six-cell window
   distinguishes the exits and stays silent forever with no message.
   Let a later write start another countdown without another loader.
2. The [second cyclic tag write](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN.md)
   [reopens the same program](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN_PORT.md).
   Recover a new length shift for arbitrary later appends. The
   [charged table](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED.md)
   puts both coefficients in the physical stock. [Four meetings](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md)
   now repeat that return. The [boundary comparison](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_WALL.md)
   succeeds for every fitting table. Even the [signed version](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_SILHOUETTE.md)
   admits a periodically moving shape. The [guard collision](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_COLLISION.md)
   excludes a rigid profile with constant tails. The [balanced return](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_BALANCED_ROUTE.md)
   removes the residue counter. The [single pulse](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_JOINT.md)
   and [six fixed tracks](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_DISPATCH.md)
   now isolate one instruction without a prior trigger, for an
   arbitrary starting state. [Three physical fields](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_JUNCTION.md)
   and a single external meeting suffice for every step. The
   [straight-line interpreter](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_SPINE.md)
   uses a single moving reader and a single fixed line through
   the origin. All its movements are causal. Its distance from
   that line still acts as an external register.
   A [two-cell decision at impact](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_GUARD_RUN.md)
   now ends a terminal trip without a return. On the selected path
   the first pair different from 11 gives 01 for halt and 10 for
   continue. Off the path those pairs have no such meaning. For
   a live result, find a physical way to end the return and launch
   the next trip without the straight-line reference.
   [Every instruction can now be read at impact](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_FLASH.md).
   The first pair carries the decision. The next 53 pairs provide
   the complete instruction. This also works for the initial visit.
   A [five-direction variant](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL.md)
   now needs just one delayed pulse on a choice of five lanes.
   Its position supplies the offset and its lane determines the
   next direction. It needs a reference line on the return. The
   same nonhalting orbit gives a false terminal pair if the reader
   misses that line. [The entire approach](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL_FENCE.md)
   is now ruled out for a finite-state turn detector with bounded
   view. Even granting the whole western half-line plus a margin of
   40,000,000 d j cells, a detector needs more than j states on the
   return from argument j. A [periodic beacon](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_BEACON.md)
   now picks the exact turn within a coarse external window. The
   reader takes the same stride from every pulse and recovers the
   direction from at most five cells after the turn. The window
   can open 570,742,200 candidates early in the fixed interpreter.
   Its location still depends on an external comparison at
   unbounded distances. Look outside the periodic region for a
   signal or change the physical trajectory.
   [Two sensors](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_PRISM.md)
   now recognize termination of every encoded two-counter program
   using one shared finite control. No time, position, separation
   or meeting test is needed. The turn is a single raw low at the
   second sensor. The sensors can be arbitrarily far apart, and
   the table changes the other path immediately. Find a physical
   route for this decision or a local detector without this
   communication. A useful check is to ask whether a translating
   boundary and periodic texture already reproduce the readings.
   [One moving marker](../../bobbin/relay/TWO_PROBE_WALL.md)
   suffices for an alternative finite controller to recognize all
   CM2 termination under the same normalized slope and reflection
   laws. This comparison uses a different table. The position of
   each arm relative to the marker stores an unbounded number.
   [An independent pair](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md)
   now dispenses with remote control altogether. Each probe has
   sixteen modes, leaves from the same pin, reads the guard and
   receives a direction and delay locally. Their return pulses
   meet exactly once. Only at that common site and date do they
   use a high bit to stop or a low bit to start the next visit.
   The two external paths still locate every visit.
   [The very same probes](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_FIELD.md)
   now provably take identical paths, make identical readings
   and meet at identical sites and dates on a medium with two
   independent motions. One periodic pattern slides east and
   one straight edge slides west. This rules out inferring the
   computational power of the underlying dynamics from these
   observations alone. On the [actual Rule 30 rows](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
   the nonhalting input (0,0) copies the terminal neighborhood of
   input (1,K) for every K. The copy agrees through K sites east,
   all the way west, from K ticks before to K ticks after and on
   any fixed phase grid. Searching at bounded offsets from the
   meeting cannot certify the visit. Seek a new event beyond the
   periodic stock or a different encoding.
   [All other starts](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_SPINE_ATLAS.md)
   are also available, including infinitely many low stop cells
   on an actual nonhalting input. A [finite-state watcher](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_SPINE_ATLAS_WATCH.md)
   cannot select the intended visits even with the whole western
   half-line and an arbitrary fixed margin east of the reference.
   [Two cell readers](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TANDEM.md)
   remove position, time and meeting tests. Each can move causally.
   A shared finite controller still reacts instantaneously to either
   reader. At later visits their separation is exactly
   181116 G d floor(i/(8229 G−1)), unbounded on every infinite run.
   The [independent pair](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT.md)
   now uses no shared control in flight. Each path turns at its own
   first low. Exactly one meeting of the return signals launches the
   next instruction. These signals are external. Check whether cells
   can carry a physical mark beyond the first low, or select the
   same encounters by a different mechanism. The independent pair
   is the strongest result here for local communication. [Two fixed
   sites](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE.md)
   suffice to reconstruct the entire register at known clock turns.
   They also decode spurious candidates, and reconstruction takes
   growing work. A [finite eastern test](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_EAST.md)
   can recognize each proposed value separately. [One moving
   cell](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_DIAL.md)
   can test the parity directly at two successive turns. A [padded
   interpreter](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_DIAL_SIGNAL.md)
   shows a halt bit on the same ray for every input at each genuine
   turn. Its unguarded sequence is always 10010110 repeated. The
   external encounter times still provide the information. The new
   [joint landing](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_CATCH.md)
   puts the raw bit at the exact place and time where the returning
   probes meet. A low starts the next trip there and a high stops it.
   The clock probe alone encounters false highs. Look for an
   intrinsic marker of the meeting that excludes those rivals.
   The [command window at launch](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_LAUNCH.md)
   now places the current instruction and stop bit at one physical
   site per visit. Only one path still changes course, at its first
   low. The other follows a straight progression after reading the
   window. Each sufficiently large rival has a valid command too.
   A [one-hot instruction](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_TRIGGER.md)
   replaces the three fields with a raw high for exactly one route.
   The clock turn and joint return still need external observers.
   A [moving pair](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_LAG.md)
   now gives the next register from equal strips that both finish
   before the following visit. Their length can be picked using only
   the previous quotient. The two start signals and the unbounded
   inverse of the strips still belong to the observer.
   Test whether an actual boundary can carry the selected signal
   and release the next pulse.
3. The [moving reader](../../bobbin/relay/TWENTY_THREE_STRIKE.md)
   visits every operand once. [One site per tile](../../bobbin/relay/TWENTY_THREE_STRIKE_PINS.md)
   determines all input data at any known tick. All [128 triangular
   gates](../../bobbin/relay/TWENTY_THREE_STRIKE_THREE.md) occur as
   one-tick operations on the current first three bits and recur.
   Gate order is fixed and information flows west in the moving
   frame. Seek a way to pass one decision into later growing
   storage. At the same time as any given gate, the
   [distant register](../../bobbin/relay/TWENTY_THREE_STRIKE_SPARSE.md)
   displays any three prescribed words on consecutive ticks.
   A [periodic scan](../../bobbin/relay/TWENTY_THREE_STRIKE_SERIAL.md)
   now recovers the same words on a single moving path, with
   external launch time and selection of sparse samples. Test whether
   Rule 30 itself groups the digits, checks a property of each word
   and emits an exact signal. A [timed write](../../bobbin/relay/TWENTY_THREE_STRIKE_DIAL.md)
   now takes three literal inputs. For every positive n the first
   missed 46-tick repeat occurs at 92n. The next tick displays the
   controlled XOR in one cell. Let an earlier write choose when a
   new operation starts. The current delay is an input parameter.
4. A [moving boundary](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_EDGE.md)
   replaces every sample used by the two-probe interpreter. Look past
   the initial low on the divider, where the boundary model has no
   guarantee. Test whether an actual Rule 30 signal can act on a
   later register. The [spacing marks](../../queue_dial/marks/README.md)
   also carry external memory. Look for an interior physical replacement.
5. The [word bus](../../general/lamp_stop/CARRIER29_RIM_DUET_BUS.md)
   and [decision tree](../../general/lamp_stop/CARRIER29_RIM_DUET_TREE.md)
   now have Lean proofs for all finite sizes. Test whether the
   stationary reply can redirect a later instruction on the same orbit.

### Verification and entry points

These targets are all on main.

```sh
cat lean-toolchain
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankProjection
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailFirst
lake build Rule30.CouplerStripeQuartetCarryResult
lake build Rule30.CouplerStripeBankWindowSharp Rule30.CouplerStripeBankWindowKeep Rule30.CouplerStripeBankWindowPhase
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOrbit
lake build Rule30.CouplerStripeQuartetResult
lake build Rule30.CouplerStripeBankLinkCascade Rule30.CouplerStripeBankLinkExample
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalCorrect
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialPair
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRepeat
lake build Rule30.CouplerStripeBankPinExample
lake build Rule30.CouplerStripeWeftResult
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastOnce
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource
lake build Rule30.CouplerStripeBankReuse
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeFixed
lake build Rule30.CouplerStripeDockResult
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepTag
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFixed
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeUse
lake build Rule30.CouplerStripeSpliceObserve
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighBeyond
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemFixed
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchWake
lake build Rule30.CouplerStripeRelayResult
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasReject
lake build Rule30.CouplerStripeIgnitionResult
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLive
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineHistory
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionFixed
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderWrite
lake build Rule30.CouplerStripeValveResult
lake build Rule30.BobbinRelayRailTwentyThreeStrikeExtension
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairRetain
lake build Rule30.CouplerStripeBridgeResult
lake build Rule30.CouplerStripeForgeResult
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchBoard
lake build Rule30.BobbinRelayRailTwentyThreeStrikeRestore
lake build Rule30.BobbinRelayRailTwentyThreeStrikeInstruction
lake build Rule30.BobbinRelayRailTwentyThreeStrikeRepeat
lake build Rule30.BobbinRelayRailTwentyThreeStrikeDialRead
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimerMemory
lake build Rule30.CouplerStripeAbacusResult
lake build Rule30.CouplerStripeDuplexResult
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceRetain
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFixed
lake build Rule30.CouplerStripeHaloResult
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteSequence
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareSubtract
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearmCycle
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedFixed
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeBoundary
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleRoute
lake build Rule30.QueueDialMarksResult
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteVectorPatch
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeAnswer
```

Audit all new public results in `tests/Audit.lean` and add each
verified module to `Rule30.lean`. Use the [build guide](../../../guide/build.md).
The full root build and Python discovery remain in progress.
The last published simulator replay checked all 280 readback circuits on 4,668
rows. Chromium passed the interactive tests at six viewport widths.
The offline archive passed with and without WebAssembly. The 311-page book and PDF archive checks passed. See the new
counter tests on pages 260–262, the 39-cell reads on pages 268–270,
the infinite chain on pages 280–283 and the alarm limit on page 299. Repeat the full checks after integrating
new work.

## 1. Make a stored result control a later write

The [protected register](../../bobbin/logic_return/PrimeFork.md) has
arbitrarily many levels. A [finite script](../../bobbin/logic_return/PrimeScript.md)
can change a selector, use the current address for a gate and leave the
final result in a protected digit. The gate consuming the independent data
bit does not yet feed the selector.

The [counter replays](../../bobbin/logic_return/PrimeSwitchReplay.md)
show a generated zero test changing a work bit. A [second replay](../../bobbin/logic_return/PrimeSwitchChain.md)
changes a single initial cell. The value generated at index 9 by
command 30 agrees with the later value at index 13 by command 62 in
both cases. A separate dyadic register lemma describes how two writes
can become the next inputs.

A [literal reader](../../general/lamp_stop/PERIOD20_MEMORY.md)
now restores its trigger and reads its changed bit on the next pass.
A second layout repeatedly toggles a target conditional on a stored
bit. With a high control it decrements a two-bit count modulo four
and computes a NAND from its current bits at every visit. Both layouts
have exact moving visit signals. The data farther west is arbitrary. The [write-chain lemma](../../bobbin/logic_return/PrimeSwitchLink.md)
traces an observed disagreement back to a single differing pin.
A [remote controller](../../bobbin/logic_return/PrimeSwitchFlight.md)
uses one varying input cell to affect writes arbitrarily far away.
At a first crossing, it can execute any prescribed finite sequence
of conditional writes, one per tick, with two prepared cells per
instruction. The path and sequence recur. The strip is preloaded.

A [four-cell travelling word](../../bobbin/logic_return/PrimeSwitchMarker.md)
now passes a computed bit from one conditional write to the next at
ticks 4 and 10. Its correction bits depend on the prepared operand
pairs, independently of the incoming control.
A [five-cell version](../../bobbin/logic_return/PrimeSwitchMarkerTape.md)
performs any finite sequence while preserving the entire unread
suffix. The delays grow as a tower of powers of two. It still has
a single bit of control and a finite list of destinations.
[Uniform spacing](../../bobbin/logic_return/PrimeSwitchMarkerInterference.md)
at multiples of four changes a later operand early for a specific
first packet.

[The counter and register](../../general/lamp_stop/PERIOD20_BANK.md)
now run together. A pulse selected by the two count bits reaches every
memory depth. The register has infinitely many changing digits, and
a physical XOR combines the selected value with each digit. On a
common schedule a single pin changes a write at any chosen tile depth.
The local NAND and the pulse are parallel computations. Every such
synchronized launch still selects the same pulse.
[Adjacent carries](../../../Rule30/Period20MemoryBankCarry.lean)
now transfer each changing result into the next digit. Every possible
finite setting of consecutive digits occurs on this orbit. The carry
rule is fixed.

[An unbounded sequence of writes](../../bobbin/logic_return/PrimeSwitchScanEndless.md)
uses seven cells on a blank background. The newest output supplies
the next input. Every finite prefix repeats on this installation.
The destination bits alternate, so the machine has no way yet to use
those destinations as independently writable registers.

A [two-tick controller](../../bobbin/logic_return/PrimeSwitchScanCycle.md)
now runs on the same seven cells. A newly computed bit selects
between distinct reversible updates of the entire remaining word.
Every tick extends the occupied word by one pair. A fixed control
prefix remains independent of every deeper pair.

[A bound for both light fronts](../../bobbin/logic_return/PrimeSwitchScanEdges.md)
rules out every deterministic finite-state halt monitor restricted
to fixed-depth exterior regions at both extremes. Its computable
deadline can depend on the patch. A head falling farther behind a
front or a stationary detector in the interior is outside this bound.

The [interior head](../../bobbin/logic_return/PrimeSwitchStrip.md)
uses a finite word between an alternating west and a blank east.
The head eventually leaves every bounded strip by the light front.
A two-bit write, read and move recurs indefinitely while active width
tends to infinity. With [two initial pins](../../bobbin/logic_return/PrimeSwitchStripPins.md)
it can give NAND, XNOR and implication after an arbitrary countdown.
NAND determines the next head site. One operand survives for a
second conditional move. A count, decision and repeated later
operations are thus present on the same orbit. [All seven transitions](../../bobbin/logic_return/PrimeSwitchStripHead.md)
now have exact return times and a physical readout on that orbit.

[A moving register](../../bobbin/logic_return/PrimeSwitchStripTrain.md)
now flips its data every eight ticks when enabled. Its accumulated bit
selects a later write. [A remote update](../../bobbin/logic_return/PrimeSwitchStripWire.md)
combines this result with two other pins and preserves the more distant
word. Initial spacing controls the one encounter.

[Repeated writes](../../bobbin/logic_return/PrimeSwitchStripRearm.md)
now consume a computed bit on every return. A 19-cell packet closes
in 256 ticks and the word gains 384 sites. The control still has
bounded period and the payload cannot change that control.

[A fixed-site comparison](../../bobbin/logic_return/PrimeSwitchStripCompare.md)
decreases two independent unary counts every 48 ticks. At the first
arrival, site 4 reports equality or strict order according to a stored
selector. Five ticks later Rule 30 clears, copies or negates another
bit at site 10 according to the order. The same geometry produces
both results. The storage continues to grow through this comparison.
[Further returns](../../bobbin/logic_return/PrimeSwitchStripCompareLoop.md)
now use the residual timer. One computed test selects another test or
an independent data bit and affects the next test on eastward visits.
The representation survives until the larger count runs out.

A [self-reloading comparison](../../bobbin/logic_return/PrimeSwitchStripCompareTimer.md)
now computes the next program bit and timer every 256 ticks. This
works indefinitely with just two timer values. The control has period
dividing four. It outruns all feedback from the growing payload.

The [timer's first result](../../bobbin/logic_return/PrimeSwitchStripCompareLaunch.md)
now travels west to a remote nonlinear gate while the timer keeps
running east. The [age test](../../bobbin/logic_return/PrimeSwitchStripCompareAge.md)
acts on every positive age of a growing register with no common
deadline. A zero age stays silent indefinitely.
[Two independent counts](../../bobbin/logic_return/PrimeSwitchStripCompareRace.md)
now choose between writing a payload twice and writing a generated
bit followed by its complement. This takes exponential preparation.
The inverse recovers both counts and the payload at any fixed tick.

On [one alternating background](../../coupler/stripe_halo/README.md)
an OR of two independently writable cells changes a physical spacing
after an arbitrarily long delay. The same result reaches the next
instruction and changes the spacing again. Seek a return path from the
changing interval to a later operand.

The [two sparse lanes](../../coupler/stripe_duplex/README.md) turn
an unbounded address comparison into a 4-, 6- or 8-tick delay. The
[adding layout](../../coupler/stripe_abacus/README.md) independently
loads a phase and a distance. Two low bits of their sum control
consecutive repairs. Three bits at a repair and retained higher
taps give the entire sum at the chosen precision.

**Next test.** Recover two freshly computed bits as independent
operands after the return. Preserve the rest of the word at a cut
that can actually occur again.

## 2. Make the signed counter branch on its own count

The [15-tick marker NAND](../../bobbin/relay/TWIN_GATED.md) preserves an
arbitrary pulse count. The [signed stream](../../bobbin/relay/TWIN_GATED_RUN.md)
proves the two-gate arithmetic and readback on every legal visit.
With a shared periodic background, two adjacent cells distinguish
growth forever from an arbitrarily late first underflow. The underflow
test samples a moving cell on a fixed schedule.

The [two-ended train](../../bobbin/relay/TWIN_GATED_REAR.md) now passes
a rear zero predicate into the front marker. One command subtracts
from the front exactly when the rear is nonzero. The modified front
can be read forever. The initial encoding already exposes the predicate
at site 377. That transfer offered no way to recover the rear magnitude.

The [407-ray transfer](../../bobbin/relay/TWIN_GATED_DOUBLE.md)
preserves both counts at launch. The next debit tests whether the
conditional subtraction left the front at zero. Both debits can be
read on a simple moving line. Recovering the entire rear from the
earlier transfer uses exponentially late samples on the same orbit.
The practical replay checks that value by inverse evolution.

The [second branch](../../bobbin/relay/TWIN_GATED_DOUBLE_FORK.md)
now turns the modified front's zero test into a physical control bit.
If the result is positive a new register grows by one each visit.
Otherwise it stays at zero. The branch consumes the front magnitude.

A [longer preparation](../../bobbin/relay/TWIN_GATED_BUNDLE.md)
preserves both counts at the modified front's location after the
conditional debit. The new front supports further commands. The full
rear is readable by an exponentially late forward sample. The native
test verifies it by inverse evolution.

A [second read](../../bobbin/relay/TWIN_GATED_BUNDLE_REREAD.md) now
uses the changed front's zero bit in XOR while preserving both
counts. A [finite replay](../../bobbin/relay/TWIN_GATED_BUNDLE_STREAM.md)
restores equal padding on both branches and accepts a common sequence
of later increments, decrements and holds. The selector test covers
both sides of zero and a separate rear value of ten.

[A repeating program](../../bobbin/relay/TWIN_GATED_BUNDLE_CHOICE.md)
keeps the original rear zero flag on a periodic stream of selectors.
Set b to 1 for positive j and 0 otherwise, and take i ≥ b.
Lean proves that after m returns the two counts read (i−b,j+m·(1−b)).
With a different common reference the same orbit reads (i−b,j−mb)
until underflow. These formulas cover arbitrary counts. The input
encodes the **original** test. After a change it can be stale.

The [fresh rear test](../../bobbin/relay/TWIN_GATED_BUNDLE_RETEST.md)
distinguishes counts 1 and 2 after both take the positive branch and
pay one unit. For all admissible inputs and a prescribed return m,
the changed count j−mb supplies a fresh zero bit z. It selects a new
sequence of increments or holds. After k returns the fresh register
has (11+z)k pulses. Lean proves the forward dates. The finite replay
uses inverse diagnostics and a separate contact intervention.

[Both pulse trains](../../bobbin/relay/TWIN_GATED_BUNDLE_RECOVER.md)
can be regenerated from this reset. At ordinary tick 9 on the same
row their counts at selector k are 76k−w and (11+z)k+w whenever
76k ≥ w, with w = 57+12m. The new pair preserves the zero bit z and
the unused periodic selector. It loses the original magnitudes.

A [finite chain replay](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN.md)
uses a hold command to restore the two original operand formats.
The two loads (1,1) and (1,2) first become (0,0) and (0,1).
The second debit is allowed on the former and reports overdraw
on the latter at tick 30,178, site 29,466. The tests cover up to
three stages. Every reported bit is sampled in forward time. The
encoder uses a fixed inverse calculation to add 21,796 cells per
extra stage.

The [chain proof](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_PROOF.md)
now handles arbitrary chosen depth. The first refused debit occurs
at r = i < j if included. A different reference gives nonnegative
counts even after the refusal. Both conventions use the same row.

[Unary division](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_DIVIDE.md)
uses a variant with a reload. A zero increments the accumulator and
reloads the divisor minus one. A positive rear decreases by one.
At a chosen depth the quotient, complemented remainder and direct
remainder indicator cells are all proved. The finite encoder never
computes a quotient.

The [aligned comparison](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ORBIT.md)
now removes the chosen depth. Stage r uses tick 780+14865r and site
68−6931r for every input. A low first occurs at r = i exactly if i < j.
The rear can be read by counting consecutive positive markers, possibly
over many later stages. A single finite patch with a fixed 21,796-cell
western period runs forever. The initial j positive records specify the
entire future sequence of rear signs. They are a unary input.

[All five commands](../../bobbin/relay/TWIN_GATED_BUNDLE_STREAM_PROOF.md)
are now available after the live debit for every legal program prefix.
A [programmable remainder table](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TABLE.md)
sets both registers. The front gains the quotient and a digit-selected
quantity. The rear takes a second digit-selected value.

The [tag result](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG.md)
uses that table with a least-significant-bit head and a terminal one.
It handles one exact `CTS.next` at any nonempty configuration of the
fixed eight-rule source, including one raw bit for an empty output.
The program and input length set the observation date. Only smaller
examples were replayed. The early phase outputs are prepared before
the later tape read and cannot have been caused by it.

[The new head](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_READER.md)
now combines with the next payload's nonempty bit to choose the
second append. A four-cell test detects exhaustion within two steps.
[Two full steps](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN.md)
now include the second append. The weighted first output selects a
periodic slot carrying the new length and payload. [Reopening](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN_PORT.md)
restores the entire program, new dividend and zero rear on a later
row. A changed length can still invalidate the shift of a later append.

[Two contacts](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_TAG_RETURN_NEEDLE.md)
remove numerical timing from the reader. Its external probe distances
can grow without bound. A separate [charged table](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED.md)
encodes a multiplier and a constant at every residue. A common reader
can find the successor using these cells. It still sets a path slope
from the measured instruction. [Four contacts](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md)
now give unbounded reuse of the same program for every fitting table.
Changing one periodic payment turns a perpetual run into a halt. The
[fixed 719-label interpreter](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_COUNTER.md)
fits with divisor 4,314 and a western period of 21,816,705,755,327,184
cells. The probe spacings remain unbounded. A [solid half-line](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_WALL.md)
with periodic motion can give all the same responses, even after
arbitrarily many returns. One fixed such motion suffices for the
719-label interpreter.

The [extra sign bit](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL.md)
distinguishes payments with identical pulse lengths. Its sequence on
one growing installation is [provably nonperiodic](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_GROWTH.md)
in visit order. A [periodically moving shape](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_SILHOUETTE.md)
reproduces the full signed interface, including that sequence. It is
a half-line with a single extra high seven sites beyond its endpoint.
The proof covers the sign and both pulse trains through their first low.
It says nothing about a later collision or feedback within Rule 30.

The [new collision](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_COLLISION.md)
combines two active rails on a 195-ray guard. The observed pairs
`10`, `01` and `11` distinguish a pulse, a zero and a positive
payment. Repeated `10` rules out the single rigid shape with constant
tails. It leaves other substitutes open.

[Balanced slots](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_BALANCED.md)
charge the correction for the residue in Rule 30 itself. The program
takes the same unscaled input patch for every table. The [four meetings](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_BALANCED_ROUTE.md)
return the unscaled successor and the same program indefinitely,
including on the fixed interpreter. There is no external residue
counter. The meetings still use unbounded spacings.

[The periodic divider](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_FLOW.md)
restores the unused suffix. A first low followed by a bounded phase
scan gives the remainder. [A translated later row](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_DIGITS.md)
admits the quotient and a reset rear. Every successive quotient is
a unary front on this one orbit.

[Two external probes](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_PROBES.md)
use a meeting to return at a frame with count a floor(i/d)+b.
Two trips implement an arbitrary residue table. The first keeps the
number while choosing a motion for the second. A raw cell 780 ticks
after and 340 sites west of the first low gives the halt bit at
each instruction. The initial direct compiler depends on external
program data. Two three-instruction tables with opposite answers
can use the very same seed.

`Relay.Fixed.correct` uses a single external table for the existing
719-label interpreter, with programs and input in the finite patch.
Its western period is 31,584,937,156 cells and the east is blank.
A single observation rule now gives a positive answer exactly for
CM2 termination. The reference probe can be arbitrarily far from the
first low. Its meeting with the reading probe is external.

[The comparison experiment](../../bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_EDGE.md)
is conclusive for this interpreter. A solid half-line whose endpoint
waits or moves one cell west according to a fixed periodic schedule
answers every probe exactly as Rule 30 does. This includes all halt
reports, starting from any compiled source instance. The path rules
can perform the necessary arithmetic by themselves.

**Next test.** Look for input-dependent returns after the first low,
using information that a moving threshold cannot supply. Check that
a generated decision actually changes the next physical operation.

## 3. Reuse a routed instruction after the alarm

[Route](../../general/lamp_stop/CARRIER29_RIM_DUET_ROUTE.md) picks an
instruction using the input weight and a computed Boolean selector.
The first of two fixed local words reports the selected bit `p`.
On the same orbit the [next gate](../../general/lamp_stop/CARRIER29_RIM_DUET_FAN.md)
gives `(!p) AND q` for the selected operand `q`.

The [balanced word](../../general/lamp_stop/CARRIER29_RIM_DUET_BUS.md)
uses the chosen bit in all 16 Boolean functions with each operand
of the selected word. A complement after each operand keeps the
header delay intact. The [decision tree](../../general/lamp_stop/CARRIER29_RIM_DUET_TREE.md)
routes the first arrival through an arbitrary finite depth of
selectors with both backgrounds fixed. The stationary words never
appear early. Turning off one trigger cell keeps both absent forever.

**Next test.** Make a result replace the header or select another
address on reusable storage. The tree supplies both branches in
advance and the signal passes through unused branches as well.

## 4. Remove the reload from the eight-rule simulation

The [fixed source](../../track/spool/forecast.md) has a precise halt bit
at offset 162,321 in each selected strip. A physical board displays one
rewrite and can report this bit at a stationary receiver. The proof for
successive operations reloads the board. Separately, [four 96-tick commands](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryGate.lean)
preserve a common 35-ray representation of two live bits.

A [returning NAND](../../track/spool/spindle_portal_shade_latch_rotor_nand.md)
makes one result select a counter load. The same command can
alternate any preset positive amount with zero indefinitely. A
separate stationary alarm at site −6 reports a false bit after any
finite script and stays silent forever on a true bit. The load
discards the old magnitude.

**Next test.** Each rewritten word must
supply the next strip and alarm input on the original Rule 30 orbit.
Prove silence between valid reports as well as correctness on a rewrite.

## 5. Reuse the five-rule count after the emitter disappears

The [five-rule queue](../../bobbin/logic_return/CyclerTwinStreamRepeat.md)
can use a generated length to select a continuation. A [second count](../../../Rule30/BobbinLogicReturnCyclerTwinPulseTransfer.lean)
can now use the bank left after the emitter is consumed. For a positive
multiple of five, the second test uses the quotient modulo five.

The [scan](../../bobbin/logic_return/CyclerTwinPulseScan.md) can consume
arbitrarily many zero residues, then enter a permanent mode with the
unused suffix intact. A [five-sweep reload](../../bobbin/logic_return/CyclerTwinPulseReload.md)
lets the last result select the next count. It consumes a prepared
pair of operands per instruction. A [fixed 210-bit word](../../bobbin/logic_return/CyclerTwinPulseAlarm.md)
in the source head stream now characterizes exhaustion for the
specified terminal programs. Its proof covers every starting time.
A [two-bit branch](../../bobbin/logic_return/CyclerTwinPulseFork.md)
now restores either program with the same independent count after
eight sweeps. At sweep thirteen that count can select the next field.
The [capacity bound](../../bobbin/logic_return/CyclerTwinPulseCapacity.md)
excludes a nonempty cycle of these particular reload programs even
if the spellings need only agree after four sweeps.

The [multiply-add script](../../bobbin/logic_return/CyclerTwinProduct.md)
passes the complete value of `(k+1)y+z` to the next instruction.
An [affine table](../../bobbin/logic_return/CyclerTwinProductDigit.md)
can select the multiplier and offset from the current low digit.
For a live count `5x+r` with `r` in `{1,3,4}`, the new count
`a[r]x+z[r]` can change the next choice on this same queue.
Each call still consumes another installed table.

**Next test.** Regenerate the operands as well as the controller.
Distinguish an autonomous sequence of unbounded duration from arbitrarily
long lists compiled in advance. A physical simulation would still need
a preserved encoding and an exact halt event.

## 6. Reduce the work of the cyclic tag observer

[A continuous probe](../../queue_dial/chase/README.md) reads at most
two adjacent cells per tick. It follows one moving path through all
commands of a compiled five-rule program. For the fixed universal
source, two externally maintained widths agree exactly on exhaustion.
The probe needs a clock and uses previous answers to steer. The
absolute dates still encode the queue.

[Wake](../../queue_dial/wake/README.md) replaces the front width
with a distributed read-only pulse relay. One rear width still
controls appends and the timeout. [Fresh](../../queue_dial/fresh/README.md)
removes the timeout. With 13 states on each comparison side, the
current marker reports low, high or empty immediately. The first
disagreement becomes the next marker and times its own deletion
with one or three pulses. A separate one-bit history test shows that
an exact positive report can coexist with speculative continuation.
Appends and loading still use a rear width.

[The stationary receiver](../../queue_dial/tint/README.md) delivers the
scheduled head or stop to sites −1 and 0 through an external relay.
Its full ungated stream is identical on equal-length inputs to the
same table. Two such inputs have opposite halting behavior. This
rules out every detector using only that stream on raw table inputs.

[Prism](../../queue_dial/prism/README.md) times both front and rear
operations by external moving signals and a finite table. It avoids
numeric width registers. The separations between signals still
provide unbounded memory. The initial input is supplied to the
scheduler in one pass. [Cut](../../queue_dial/cut/README.md)
proves that no finite-state reader of the stationary packets can
identify exactly the command dates. This holds even for the recurring
raw input `10000`, with arbitrary fixed lag and warmup. An alarm that
skips ordinary commands is outside this bound.

[The alarm-only test](../../queue_dial/coda/README.md) covers any
passive finite-state reader of these packets, including an arbitrary
finite starting offset. Lean gives a finite procedure deciding whether
it ever signals. A computable setup for all CM2 inputs with the correct
eventual alarm would therefore decide CM2 halting, contradicting
[Dudenhefner's Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
The reduction uses that external theorem. It leaves active probes or
unbounded timing mechanisms open.

[Pin](../../queue_dial/pin/README.md) puts input-dependent raw bits
on one row at each scheduled command. Sites 1 and 0 suffice for the
first report at tick 4. Both offsets on later commands are functions
of the command number alone. The initial width is visible on the
finite patch. No copy of the input survives in the observer. Lean
proves a unique scheduled alarm exactly for source termination.
Every seed starts on the same comoving orbit, so even a test of
the entire future comoving row at every tick cannot give the correct
answer on all raw inputs.

[A single positive cell](../../queue_dial/pin/TONE.md) now suffices
at each visit. At tick 2, site −2 gives the first alarm. A low leads
to a second sample at tick 4, site 0 for the data bit. Every later
visit uses one moving line with a rank-dependent phase and offset.
The data read strictly precedes the next visit even for an empty
appendant. The schedule is external.

[Beacon](../../queue_dial/beacon/README.md) removes the initial length
input. The first high at site zero opens the exact Pin row and sets
the scale of an external rear reflector. Its absolute position is
part of the initial encoding. Timing and access to the moving lines
remain external.

[A continuous pair](../../queue_dial/pin/ROVE.md) combines the
startup signal with scans of raw cells. It needs no input copy,
reference orbit or tap table. The pair moves west to the first
one, follows that side east and samples for exhaustion eight front
laps after launch. If live it obtains the head after twelve laps.
The delay between launches still uses two external scales.

[Kite](../../queue_dial/kite/README.md) puts the receiver at site
zero. A regular external network reports a colored packet every six
ordinary ticks. It selects the correct commands using local messages
and two moving reflectors. Its state spreads over unbounded space.
The Rule 30 row never receives a message.

[Orbit](../../queue_dial/orbit/README.md) now recovers the rear
timing after each append and discards the temporary clocks. The
receiver still holds a growing front distance and uses distributed
comparison latches. The Rule 30 seeds differ only by translation.

[Sieve](../../queue_dial/sieve/README.md) sends a single binary stream
along a series of external filters. Only one activation packet varies
with input after aligning the first high. The filters recover both
commands and return the halt answer to a stationary receiver. The
amount of distributed state still has no fixed bound.

[Anchor](../../queue_dial/anchor/README.md) gives locally recognizable
ends under all translations. [Glint](../../queue_dial/glint/README.md)
uses up to six actual returns of Rule 30 cells for each timing operation.
Its external saved word can still distinguish every live queue of the
same length.

[Arc](../../queue_dial/arc/README.md) replaces that distribution with
three saved depths and one moving mark. A separate [counter interpreter](../../queue_dial/marks/README.md)
needs only three remembered spacings and order comparisons on the two
rightmost highs. Two spacings represent its counters. For one pair of
compiled inputs, the entire moving future of the halting example is a
suffix of the nonhalting one. A raw pattern cannot separate them.

**Next test.** Generate the waiting intervals on the Rule 30 row.
An unbounded scheduler can make a simple periodic stream appear
to compute. Check where each decision is made and stored.

## What counts as a proof?

Use an established universal model and cite its universality theorem.
Give an effective encoding of programs and inputs as finite changes
between fixed periodic backgrounds. Prove in Lean that autonomous
Rule 30 evolution preserves the simulated configuration for every step,
including access to unbounded storage. Prove that a specified observable
event occurs if and only if the source halts, with no timeout or external
updates. A fixed local word is sufficient. Another event needs an equally
precise recognition rule and a proof excluding false positives.

The [prediction results](../../general/complexity/POSITIVE.md) and
[finite experiments](../../../tests/README.md) are useful independent
checks. A family of circuits sized for a chosen running time cannot by
itself establish this halting equivalence.
