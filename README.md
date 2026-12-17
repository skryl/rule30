# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Structures](https://rule30.computer/#structures)** ·
**[Rule 110 simulations](https://rule30.computer/#circuits?category=simulation)** ·
**[Universality](https://rule30.computer/#proof)** ·
**[Short proof](https://rule30.computer/rule30-proof.pdf)** ·
**[Full whitepaper](https://rule30.computer/rule30-computer.pdf)**

## Universality in Rule 30

**[Aleksey Skryl](https://github.com/skryl) + Astra 6.3** · 17 December 2026 ·
[Preprint](https://rule30.computer/rule30-proof.pdf) · [LaTeX source](paper/proof.tex) ·
[Lean theorem](Rule30/TrackPairReadSnapshotTheorem.lean#L69)

We prove universality for a precise halting test. Encode any two-counter machine
and input in one finite patch on a blank background. Let Rule 30 run without
intervention. A fixed external test of the newest row accepts arbitrarily late
if the machine halts and never accepts otherwise. **Eventual acceptance is
Σ₁⁰-complete** under computable many-one reductions.

The width W between the outermost 1s determines a possible deletion history
for a fixed eight-rule cyclic tag system. The reader checks the proposed
appendants and selects a test. A block of at most ⌊log₂ log₂ W⌋ adjacent
cells at a fixed offset from the right edge must be all zero. This checks the
candidate against the actual input. Finding the ends and computing the
schedule are additional external work. No timestamp or earlier row is needed.

[Try the test](https://rule30.computer/#simulator?computer=eight&study=current-row) ·
[Why Cook’s halt test fails on these encodings](https://rule30.computer/rule30-proof.pdf#page=6) ·
[Full computation and the two readings](Rule30/TrackPairReadSnapshotOrbit.lean)

A fixed local signal for arbitrary programs is still open. The original
encoding repeats every finite collision on every other input. Adding a distant
1 enables the width test. [All 14-bit spatial words and all 15-tick traces](TRACK_SNAPSHOT_COOK.md)
occur on these seeds, even on divergent inputs. These obstructions are specific to
the constructions in the proof.

Run `lake build Rule30.TrackPairReadSnapshotTheorem Rule30.TrackPairReadSnapshotOrbit Rule30.TrackSnapshotCookAllCM Rule30.TrackSnapshotLimitTable`
to check the main reduction and its comparisons. Run `make short-proof` to
build the preprint.

## Run a program

One row of black and white cells spells **RULE 30** in 56 instructions.
The initial row holds the program and two input bits. Every tick, every
cell applies `left XOR (center OR right)`. The simulator reads one output
bit per instruction. All 316 ticks run without outside input.

**Choose a computer** from the title on the [Simulator](https://rule30.computer/#simulator).
Each has its own program editor or editable input, instruction set, playback and share link.

| Computer | What you can program | What runs on screen |
| --- | --- | --- |
| [Simple computer · 2 bits](https://rule30.computer/#simulator) | Chain [16 Boolean instructions](https://rule30.computer/#simulator?op=7&ab=11) on two bits. Pick a truth table row to run it. | Rule 30 cells, four register states |
| [Ternary computer · 2 trits](https://rule30.computer/#simulator?computer=trits) | Move, branch, copy, add and count with two registers holding 0, 1 or 2. | Rule 30 cells, nine register states |
| [Cyclic tag system · 5 rules](https://rule30.computer/#simulator?computer=bobbin) | Program a growing queue with five repeating rules. [Compare all 16 gates](https://rule30.computer/#simulator?computer=bobbin&run=loop00&k=364) on one loop with four inputs. | Full Rule 30 program, live queue, fixed alarms on restricted inputs and [returning writes](https://rule30.computer/#simulator?computer=bobbin&study=feedback) |
| [Cyclic tag system · 8 rules](https://rule30.computer/#simulator?computer=eight) | Edit four letter rules, try [unbounded growth](https://rule30.computer/#simulator?computer=eight&run=grow) or follow [Collatz steps](https://rule30.computer/#simulator?computer=eight&run=collatz). | Rule 30 execution, live commands, fixed alarms and the [width test](https://rule30.computer/#simulator?computer=eight&study=current-row) |
| [Two-counter computer](https://rule30.computer/#simulator?computer=universal) | Edit a two-counter program. Step through its [compiled cyclic tag table](COMPASS_ABACUS.md) down to the [last high](https://rule30.computer/#simulator?computer=universal&example=transfer&step=7&pop=591). | Compiled Rule 30 run with an external reader and a [direct physical transfer](https://rule30.computer/#simulator?computer=universal&study=transfer) |

### Eight instructions suffice at the source level

[Lean verifies](Rule30/DoubleRelayBobbinTrackTwo.lean) that every finite
two-counter program compiles to an [eight-phase cyclic tag program](DOUBLE_RELAY_BOBBIN_TRACK.md).
Seven entries stay fixed. Phase 5 writes a word that encodes the program.
The initial tape carries the starting label and counters. The same eight
rules run every input for that program, with no step bound, and the
queue empties exactly on halt.

Compiling the [719-label interpreter](DOUBLE_RELAY_BOBBIN_UNIVERSAL.md)
once gives [one fixed set of eight rules](Rule30/DoubleRelayBobbinTrackFixed.lean).
Every source program and its data now fit in the starting tape.
There is an [exact replay of the compiled binary sweeps](DOUBLE_RELAY_BOBBIN_TRACK_SYMBOLIC.md),
including a 547-digit count of raw commands.

[Watch phase 5](https://rule30.computer/#simulator?computer=eight&run=track&k=141)
on the example word `1011`. Change the word or the input, then advance a
sweep or a single bit. Compiled programs use much longer words. A
moving observer can follow them on Rule 30. The remaining goal is a fixed local alarm for this universal family.

**[Watch the halt signal](https://rule30.computer/#simulator?computer=eight&run=track&payload=00100&bits=1000000010000000100000001000000010000000&k=170)**
on the tag command clock. Highs at commands 150, 160 and 170
predict exhaustion at 200. [Flip one input bit](https://rule30.computer/#simulator?computer=eight&run=track&payload=00100&bits=1000000010000000010000001000000010000000&k=52)
to see a 192-command loop. The first two readings match and the
third misses. [Lean proves](DOUBLE_RELAY_BOBBIN_TRACK_THREE.md) that
three highs spaced ten commands apart detect halting on every
compiled input. The intervals between commands in Rule 30 ticks
vary with the data.

The [timing-only detector](TRACK_CLOCK.md) listens to one unlabelled
pulse per command. Count the ticks between pulses modulo seven.
The residues 0, 1, 2 and 4 mark possible halt signals. Three marked
gaps ten commands apart detect halting for every compiled input.
The listener needs only a seven-position timer and twenty bits
of history. Counting the phases from the first command reduces
the history to [three flags](Rule30/TrackClockWheel.lean).
The command clock still comes from an external reader.
An [independent Rule 30 receiver](FORWARD_LOOM_TRIO.md) can process a
supplied stream of command bits and sound a repeating physical alarm.
Connecting the running queue to a stationary receiver remains open.

**A [repeating halt signal](TRACK_CLOCK_REPEAT.md) survives a late start.**
The nonerasing eight-rule interpreter keeps running after the simulated
program stops. It repeats the signal every 40 commands. Once it settles,
the timing listener can join at any command and catch it in 61 consecutive
pulses. The observer can disconnect between listening attempts.

The [stationary three-input gate](FLARE_TRACK_COINCIDE.md) breaks the
heartbeat at site 2 when all three supplied bits are high. The ordinary
compiler also exposes its [three final highs on one moving ray](TRACK_SINGLETON.md).
The two installations still need a way to carry the bits from that
moving readout to the fixed gate for arbitrary computations.

[Why the five-phase repeat alarm cannot simply be reused](TRACK_RETRY.md)
shows both failure modes. The old sender can stay silent forever on
an input the new rules drain. Watching for its four cells continuously
on the new encoding gives a hit at tick 2 even on an infinite loop.
The [new moving reader](FORWARD_LOOM_SPUR.md) uses one Rule 30 bit
per command and a nine-state detector. Two external integer counters
still determine where and when to read.

**[Search the structure dictionary](https://rule30.computer/#structures)** or
[read it here](guide/structures.md). Choose a function such as moving
signals or storing data, then play the cells one tick at a time.
Violet marks the watched columns, amber shows the inputs one tick
earlier, and green shows the reading. Both Structures and Circuits
let you search by name or function. Pick a topic, hide the list to
enlarge the run, and use **Share** beside Search to copy the current tick.
In Structures, **−** and **+** zoom around the watched sites. Select
the percentage to fit the whole preview again. A shared structure link
also remembers the zoom level.
Compare a [station](https://rule30.computer/#structures?term=station)
with a [relay](https://rule30.computer/#structures?term=relay), or an
[external reader](https://rule30.computer/#structures?term=external-reader)
with a [physical alarm](https://rule30.computer/#structures?term=physical-alarm).

[![Rule 30 spells seven characters one bit at a time. Watch the recording.](docs/rule30-demo.gif)](https://rule30.computer/rule30-demo.mp4)

**Which halt test is proved?** The [universality theorem](#universality-in-rule-30)
uses the trimmed width and one block in the newest row. On the original
layout a separate [moving reader](COMPASS_QUEUE.md) follows every step of
the cyclic tag computation. A [halt routine](COMPASS_SIREN.md) writes a
logical stop symbol. Recognizing a halt by the presence of a fixed local
signal throughout an unrestricted universal family remains an open goal.

### Bobbin and the halt signal

Bobbin repeats five rules, `10000`, `00100`, `01000`, `0`, `00110`.
Pop one bit per command. A one appends the current rule. A zero appends
nothing. Advance the instruction either way. **An empty queue halts.**
For example, `0001 → 001 → 01 → 1 → 0 → empty`. The last zero was
written during the run. Rule 30 itself continues to evolve.

[Two record types plus one zero](FORWARD_LOOM_BOBBIN_FIFO.md) encode
every input of this fixed table. Bobbin can compare [two independently
encoded numbers of arbitrary size](FORWARD_LOOM_BOBBIN_DEPTH.md).
It empties exactly when they are equal. This rules out finite-state
recognition of its halting inputs. The representation grows exponentially
with depth.

Bobbin also executes [arbitrary finite NAND circuits](FORWARD_LOOM_BOBBIN_CIRCUIT.md).
Every input and gate value returns as a raw Rule 30 bit on one
trajectory, in circuit order. An external reader selects the moving
cells. On a separate [386-bit example](FORWARD_LOOM_BOBBIN_CHAIN.md)
a generated NAND changes whether the source empties.
The [finite circuit compiler](FORWARD_LOOM_BOBBIN_EXACT.md) can also
make the queue empty or select between two future programs.
In the [125-bit loop](https://rule30.computer/#simulator?computer=bobbin&run=loop00&k=357)
two input slots select four runs. Their head bits implement NAND at
command 357, AND at 360 and XOR at 364. With input 00 the full tape
and phase [repeat after 170 commands](FORWARD_LOOM_BOBBIN_ROTOR.md).

The [two-input clock experiment](FLARE_BOBBIN_SINGLE.md) has a fixed
alarm at site 2. Four packet attempts miss and the fifth succeeds.
For longer inputs, [YYX0](https://rule30.computer/#simulator?computer=bobbin&run=yyx&k=54&t=38)
is a missed halt. [XXXXX Y0](https://rule30.computer/#simulator?computer=bobbin&run=fivex&k=68&t=105)
is a false alarm. [Both failures](FLARE_BOBBIN_PREFIX.md) persist on
every station length for this receiver.
The [six-record classifier](HIDDEN_TILE_HOLLY_APEX_SEXTET.md) answers
all 64 settings with a stationary detector. **Bobbin universality is
open.** The finite compiler still needs a way to reuse its working
space indefinitely. The [physical signalling requirement](FORWARD_LOOM_BOBBIN_MACHINE.md)
also applies to [alternative eight-phase tables](TAG_EIGHT.md).

| Try an ordinary trajectory | What the cells show |
| --- | --- |
| [Four Bobbin records](https://rule30.computer/#circuits?demo=growth&mode=bitqueue&t=40761) | [Four independent inputs](HIDDEN_TILE_HOLLY_APEX_SOCKET.md) rotate and complement. The first pass takes four returns. |
| [One NAND feeds another](https://rule30.computer/#circuits?demo=growth&mode=nandpair&t=86793) | A different control keeps both inputs and both answers. [Spindle](FORWARD_LOOM_SPINDLE_CIRCUIT.md) also connects two actual Bobbin pair computations. |
| [Repeated sends](https://rule30.computer/#circuits?demo=growth&mode=repeater&t=173456) | On [restricted Bobbin tapes](FORWARD_LOOM_RETRY.md), every empty return produces `0110`. A closed receiver can accept a later copy. |
| [Miss then catch](https://rule30.computer/#circuits?demo=growth&mode=drain&t=273) | A [different two-rule program](COMPASS_QUEUE_FLARE_RESEND_DRAIN.md) empties at 57. The packet at 227 misses, the copy at 273 lands and the first `00` at site 2 ends at 303. |

**Can Rule 30 simulate Rule 110?** [Choose a simulation](https://rule30.computer/#circuits?category=simulation)
or [see the proof checklist](https://rule30.computer/#proof?route=simulation).
The experiments separate the size of the row from the number of updates.

- **Two whole rows.** [Watch both updates](https://rule30.computer/#circuits?demo=growth&mode=fold2&t=957)
  fill in from the center out. [Duplex](FORWARD_LOOM_BRAID_DUPLEX.md)
  reads the input once. A [two-sided variant](FORWARD_LOOM_BRAID_DUPLEX_FOLD.md)
  copies original neighborhoods. Every position has two physical
  readings seven ticks apart. The display collects them over time.
  [Atlas](FORWARD_LOOM_ATLAS.md) aligns any finite interval at one
  tick, with very large gaps.
- **Any depth chosen before startup.** [Carousel](FORWARD_LOOM_CAROUSEL.md)
  uses three generated values to compute the next answer. It takes
  copies of the original input and a depth-dependent program.
  The [finite construction](Rule30/ForwardLoomCarouselFinite.lean)
  works between zero backgrounds.
- **Feedback for unlimited time.** [A gate](FORWARD_LOOM_BRAID_CHAIN110.md)
  can reuse its result as its next left input, with the other two
  supplied by a tape. A [two-cell strip](DOUBLE_RELAY_REEL.md)
  repeats both updates indefinitely with fixed neighbors. The
  [three-cell strip](https://rule30.computer/#circuits?demo=growth&mode=strip110&t=12)
  regenerates all three answers every six ticks. [Flip a generated
  cell](https://rule30.computer/#circuits?demo=growth&mode=strip110&word=001%2FA&t=18)
  to change the phase of every later middle bit.
  A [four-cell ring](https://rule30.computer/#circuits?demo=growth&mode=ring110&t=15)
  updates forever from all sixteen starts. Select
  [one diagnostic pulse](https://rule30.computer/#circuits?demo=growth&mode=ring110&word=0000%2FB&t=15)
  to change an all-zero run into a cycle. [Skein](FORWARD_LOOM_SKEIN.md)
  closes all three inputs at a fixed site for nine starting phases.

[Why a wider packet needs history](SIMULATION110_CAPACITY.md). Rule 110 can
merge many inputs into one output. Rule 30 retains the rightmost difference.
At the ring’s current timing, a clean return to a unique code cannot cover
all inputs at width 20. The open step is one initialization that keeps
updating a growing region and exposes a halt event without a deadline.

**Can a live bit interrupt a clock?** Compare a
[preloaded command](https://rule30.computer/#circuits?demo=growth&mode=pulse110&t=96)
with a [generated enable](https://rule30.computer/#circuits?demo=growth&mode=bell110&t=78).
At ticks 17 and 56 the same eight blank cells reach the receiver.
The ninth bit changes the answer from 001 to 010. Six consecutive
lows in [one column](https://rule30.computer/#structures?term=moving-alarm)
detect the first break. The starting column moves between tests.
This [four-state loop](FORWARD_LOOM_BRAID_BELL110.md) repeats.
A separate [stationary receiver](FORWARD_LOOM_BRAID_BELL110_CLOCK.md)
compares both settings at site −878. The entire clock differs by
one missing high per 69,936 ticks.

**What can a fixed alarm detect?** On the program
[(00, 01)](COMPASS_QUEUE_FLARE_REEL_FULL.md), site 2 shows two consecutive
lows exactly on runs that exhaust the tape. This holds for every finite
input, including the empty word. [Forest](FLARE_FOREST.md) covers any table
whose appendant lengths are divisible by its phase count. Initial barriers
can already decide which runs keep going in these decidable cases.
[Pin](COMPASS_BELL_SEVEN_SOUND_RIVET_PIN.md) and
[Rail](COMPASS_BELL_SEVEN_SOUND_RIVET_RAIL.md) instead let live data
control a stationary oscillator, with the sampling time fixed at setup.

For [arbitrary programs](FLARE_PARTIAL.md), the site 2 alarm has no
false positives. It misses halts if the length of any word actually
appended is not a multiple of the phase count. The installer prepares
the pulse at startup. A [stationary tag machine](HIDDEN_TILE_HOLLY_SIXTEEN_TAG.md)
can keep checking its own writes indefinitely on ten starting tapes.
The [whitepaper](https://rule30.computer/rule30-computer.pdf#page=178)
compares the two guarantees and the remaining gap.

**A queue can now stop a clock during execution.** For the program
`(11, 00)`, [Scan → Meter](CYCLIC_SCAN_CANAL.md) works on every finite
binary input. The same bit produced by the FIFO scan is written at +5,
stored at −2 and read back at −7. Watch only site −26 for two lows.
They occur exactly when the source eventually empties. This particular
program has a decidable halt test. The transfer happens once, in a slot
set by input length.

**Can a moving head still reach the clock much later?** In
[Drift](COMPASS_QUEUE_FLARE_DRIFT.md) the live tape regenerates
`01` every 286 ticks. On any lap n, flipping its generated bit at
site 597 + 286n makes site 2 report its first double zero at tick
1,194 + 858n. This tests the channel with an outside intervention.
The open problem is to make the running program choose that late
change on its own.

**How much can it reread?** [Echo](CYCLIC_SCAN_ECHO.md) scans entire
generated tapes on one orbit. Choose any finite number of passes at
startup. Each needs its own reader, and after the second tape the
same data recur. In [Shift](COMPASS_GROWTH_COUNTER_RACE_PAIR_TAG_SHIFT.md)
a fixed station reads arbitrarily many generated pairs, all identical.
Changing one bit of a generated pair can switch the entire future.
The next challenge is to combine repeated reads at a fixed station
with an unbounded number of independently changing records.

[Returning tag head](https://rule30.computer/#circuits?demo=growth&mode=fourtag&t=208611) ·
[Empty tape alarm](https://rule30.computer/#circuits?demo=growth&mode=fourtag&word=00&t=76353)

**Can a queue actually run in a loop?** Yes. [Four Tag](HIDDEN_TILE_HOLLY_FOUR_TAG.md)
implements the bounded cyclic tag program `(110, ε, ε)`. With the
same background, change only site 2,571. The tape `10` cycles through
`0110 → 110 → 10` forever. A generated one drives the next append.
The tape `00` empties after two pops. The clock at −850 first misses
a high at tick 76,353. The tag tape has at most four bits.

[Four Station](HIDDEN_TILE_HOLLY_FOUR_STATION.md)
returns to the same physical sites every 69,537 ticks. The same
instruction makes `0100 → 1001 → 0010 → 0100` recur forever, while
`1100 → 1000 → 0000` loses the first high at site −850 on tick
140,365. The return holds three independent bits. The all-zero
word serves as its stop state. [Rivet Free](COMPASS_BELL_SEVEN_SOUND_RIVET_FREE.md)
takes any initial data from site 2 eastward and repeats a comparison
every 26 ticks until its first missed high.

| Try a run | What the proof gives | What remains |
| --- | --- | --- |
| [Four Tag](https://rule30.computer/#circuits?demo=growth&mode=fourtag&t=208611) | A generated one returns to its original contact and controls the next append. | The tape fits four slots. |
| [Four Station](https://rule30.computer/#circuits?demo=growth&mode=station4&t=65416) | Follow a written bit from the tail to the head over four turns. | Eight different words return. |
| [Generated relay](https://rule30.computer/#circuits?demo=growth&mode=taglink&t=1698) | Two generated slots control a distant alarm at −3. | Only four input tapes. |
| [Rivet](https://rule30.computer/#circuits?demo=growth&mode=rivet&t=649) | The same receiver checks any evolving eastern data once per lap. | A failed check must indicate actual halting. |
| [Poll](https://rule30.computer/#circuits?demo=growth&mode=poll&word=000011&t=1894) | Two changes in a periodic clock cause the receiver to drain. | The changes are set at startup. |
| [Scan → Meter](https://rule30.computer/#circuits?demo=growth&mode=scanmeter&t=458661) | Compare 01 and 11. Flip one physical scan decision at tick 14,510 and the clock changes course. | One transfer for the program (11, 00). |
| [Thirteen](https://rule30.computer/#circuits?demo=growth&mode=thirteen&t=2880) | A single high releases a waiting queue. The alarm at −11 marks the empty command exactly. | The sender marks a fixed early event. |
| [Return to a writer](https://rule30.computer/#circuits?demo=growth&mode=recall85&word=0%2F0000111&t=1758) | A selection stored beyond site 84 controls a writer that accepts further data. | The control anticipates two possible stored words. |
| [Coded command](https://rule30.computer/#circuits?demo=growth&mode=meter&word=101%2FN&t=125) | Flip one input and try new interference every tick. A majority of ones sends the same stop command. | This decision is scheduled. |
| [Live vote](https://rule30.computer/#circuits?demo=growth&mode=vote&t=136514) | Program a bit with three instructions. Toggle any one write error and watch the next read stay correct. | Protection applies to one write cell at specific ticks. |
| [Cadence](https://rule30.computer/#circuits?demo=growth&mode=cadence&t=91) | Two independent bits select zero, one or two recurring pairs. Site 3 signals only in the first case. | The demo uses four support rows. [Plane](https://rule30.computer/#circuits?demo=growth&mode=plane&t=120) now uses just one for all 16 inputs. |
| [Stop packet](https://rule30.computer/#circuits?demo=growth&mode=exchange&t=770) | Change one generated bit. Then exchange just the arrival packet to restore the earlier alarm. | Both branches signal. |
| [Error correction](https://rule30.computer/#circuits?demo=growth&mode=repetition&word=101&t=389) | Flip any one copy of `111`. [All four versions](WATCH_HEAD_CANAL_REPETITION.md) send the same packet and miss the same high. Every version of `000` with at most one error stays quiet forever. | The frame must be intact. A running program still has to supply the message. |
| [Pair Feed](https://rule30.computer/#circuits?demo=growth&mode=pairfeed&t=88) | [Two generated pairs](QUICK_STOP_PAIR_FEED.md) wait together in a five-slot queue. Change either input at initialization. Both pairs are later read in order. | Four initial tapes are covered. All four empty. |
| [Holly](https://rule30.computer/#circuits?demo=growth&mode=holly&t=210058) | Change only site 73 and [switch a live queue to halt](HIDDEN_TILE_HOLLY_SWITCH.md). A fixed word at −850 identifies every empty turn. | The queue uses eight tape codes. |
| [Wheel](https://rule30.computer/#circuits?demo=growth&mode=wheel&t=429575) | [The same port](FORWARD_LOOM_WHEEL.md) admits another bit every 206,750 ticks. Invert the first arrival and compare the third read. | Only two items fit at once. The XOR example reports state 00 and keeps running. |
| [Forge](https://rule30.computer/#circuits?demo=growth&mode=forge&t=1699) | On `01010`, [a generated one](FORWARD_LOOM_FORGE.md) issues 11 after the original tape has been read. Compare `010100`. | The mark means a write. [Repeated unmarked passes](FORWARD_LOOM_FORGE_DRIVE.md) use stations farther east. |
| [Tripwire](https://rule30.computer/#circuits?demo=growth&mode=tripwire&t=704) | [One queue controls another](QUICK_STOP_TRIPWIRE.md). The delivered word picks an exit after 42 or 46 laps. | Every tested delivery eventually signals. |

**Has a computed bit come back to the clock?** In
[Recall](FORWARD_LOOM_RECALL.md), two cyclic tag runs differ in one input
bit. A conditional write returns after 51 vacant groups and a clearing
interval. At tick 1468 the two rows agree everywhere through site 84.
Flipping only site 85 on either run switches whether site 0 ever misses
a high. The controller anticipates the two possible stored words. A
[second writer](FORWARD_LOOM_REJOIN.md) now accepts arbitrary further
inputs after this return. Repeating the storage return itself remains open.

[Tandem](FORWARD_LOOM_TANDEM.md) returns two stored bits to
one writer. [Ring](HIDDEN_TILE_HOLLY_FOUR_RING.md) lets a departing
head choose the new bit in a moving four-slot queue. In a separate
[stationary example](WATCH_HEAD_CANAL_METER_THIRTEEN_CYCLE.md)
for the program `(0, 1, 01)` on inputs `ab1`, the first `1001` at −3
coincides with the first empty tape. Three inputs loop forever.
Two [generated writes](WATCH_HEAD_CANAL_METER_THIRTEEN_LINK.md)
can now also deliver that decision to a remote receiver. The delay
increases with physical separation.

**Can it correct errors while running?** [Toggle](HIDDEN_TILE_HOLLY_TOGGLE.md)
computes any Boolean function of three queued bits and writes the
result back. [Vote](HIDDEN_TILE_HOLLY_VOTE.md) uses those slots to protect
one changing bit. Hold, invert, clear or set it in any order. Read
site 1188 once per instruction. One bad write in any three consecutive
writes at site 1184 leaves every output correct, even indefinitely.
Two adjacent errors can defeat it.

[Poll](WATCH_HEAD_CANAL_POLL.md) needs only three possible flips
in a periodic clock. At the first occupied address, any two flips
trigger the same first alarm. One flip there blocks all later
requests. An error at an earlier unused address can therefore
silence a valid request.

A [three-cell command](WATCH_HEAD_CANAL_METER_VOTE.md) also tolerates
one wrong copy. After two laps the majority controls a real queue
append. On a send the alarm sounds at tick 125 even if everything east
of site 6 changes on every write tick, and everything east of −2
changes on every reread tick. The decision is scheduled at startup.

**Can a moving sender stop a stationary queue?** [Meter](WATCH_HEAD_CANAL_METER.md)
writes 11 and rereads its one forever. One change at initialization lets
a growing queue send a packet. The stationary queue writes 10, drains,
and site −26 shows its first `00`. Restoring just the incoming bit
keeps it running forever. This sender marks a fixed early event. The
[general delimiter](COMPASS_SIREN.md) still needs a physical connection.

The [13-tick receiver](WATCH_HEAD_CANAL_METER_THIRTEEN.md) needs only
one high at site 1 on a singleton command with the right western clock.
The first vertical `00100` at site −11 ends on the empty command itself.
A [collision between different launches](QUEUE_VETO.md) explains why
watching just the moving tag suffix can still produce a false alarm.

**Can the alarm listen continuously?** Yes for restricted machines.
[Tripwire](QUICK_STOP_TRIPWIRE_EXCHANGE.md) receives a packet from a
moving queue at tick 770. Exchanging three cells swaps alarm ticks
846 and 890. [Cadence](QUICK_STOP_CADENCE.md) alternates its head
between sites 31 and 30. On all 63 inputs through length five,
site 3 reports once on each of the 49 halts and stays periodic forever
on the other 14. [Pent](DOUBLE_TAPE_PENT_PULSE.md) can check one column
at four fixed offsets on every tick, even through changes of program.

**Can an alarm compare two growing inputs?** [Bell Meet](COMPASS_BELL_SEVEN_SOUND_MEET.md)
starts two tag runs on separate sides of a fixed boundary. The four
cells from −3 through 0 show `0010` exactly if the eastern tape
empties first. Either side can start with arbitrarily many copies
of `10`. Each half is prepared without knowing the other length.
In [Clash](COMPASS_BELL_SEVEN_SOUND_CLASH.md) a tie cancels the signal
and preserves the clock. This compares populations and loses their order.

**Can a logic gate control what happens next?** All 16 Boolean gates
now feed a [stationary writer](FORWARD_LOOM_BRAID_BRIDGE.md). The
answer at site 21 on tick 12 selects its phase at tick 60. The two
operands change only sites 31 and 23. A separate
[four-slot queue](HIDDEN_TILE_HOLLY_FOUR_FIFO.md) can shift and write
a constant, copy or invert its youngest bit. Adding a new slot as
needed and returning it to the writer are still open.

**Where is the storage limit?** [Holly Span](HIDDEN_TILE_HOLLY_SPAN.md)
retains three generated decisions across an arbitrary number of older
blocks. [A single column](HIDDEN_TILE_HOLLY_SPAN_PLATE.md) reports exhaustion. [Octet](FORWARD_LOOM_OCTET.md) holds eight admissions in a
moving window. A [NAND gate](FORWARD_LOOM_OCTET_GATES.md) combines
the oldest one with a second one written 50 ticks later. [Bell Spool](COMPASS_BELL_SEVEN_SOUND_SPOOL.md)
handles arbitrarily many identical pending pairs. No construction
yet combines arbitrary independently generated data, indefinite
operation and a fixed alarm for a universal program. Two uninterrupted
[station clocks](STATION_CAPACITY.md) bound how much independent
information can survive to their west.

**Can the queue write its halt signal at runtime?** Yes. The
[general queue](COMPASS_QUEUE.md) accepts any binary input. On the first
marked step [Siren](COMPASS_SIREN.md) appends `0110`. Every subsequent
logical queue contains `11`, which was absent on every earlier one.
The four bits occupy an encoded queue whose position and spacing
change. To trigger a stationary oscillator, a genuine write has to
reach its input, and the clock must stay on time at **every** tick
of any run without such a write.

**[Watch the program write 0110](https://rule30.computer/#circuits?demo=growth&mode=qflag&t=170).**
On the [41-bit sender](WATCH_HEAD_CANAL_CHIME.md), the first command
puts the four output bits at sites 201, 200, 198 and 195. Site 0
[misses its high at 1,169](https://rule30.computer/#circuits?demo=growth&mode=qflag&t=1169).
Change any combination of those four cells at tick 170. All 15 other
words keep the oscillator in phase forever. Try
[turning off a rule bit](https://rule30.computer/#circuits?demo=growth&mode=qflag&word=RULE&t=170)
to preserve that same `0110` and suppress the alarm. The surrounding
cells matter. [Damage and repair](WATCH_HEAD_CANAL_CHIME_REPAIR.md)
restores one missing data bit and brings back the alarm two beats
later. This program writes the word on its first step.

**[Watch a fixed head rewrite its own queue](https://rule30.computer/#circuits?demo=growth&mode=loopback&t=11).**
[Loopback](QUICK_STOP_LOOPBACK.md) reads site 22 every 11 ticks.
On input `01` it writes `11`, reads the new symbols, and repeats
forever. [Change the input to 10](https://rule30.computer/#circuits?demo=growth&mode=loopback&word=10&t=43)
to see the clock at site 3 signal with an extra high 21 ticks
after the queue empties. The detector is proved for all seven inputs
through length two with the fixed program (ε, 11).

**[Follow a write behind an older bit](https://rule30.computer/#circuits?demo=growth&mode=triplet&t=22).**
[Triplet](QUICK_STOP_TRIPLET.md) uses three slots and the table (ε, 01).
On input `010`, the tape goes from `10` to `001` at tick 22.
The original third item comes first, followed by both generated bits.
All 15 starting tapes through length three share a detector at site 3.
The [two length flags](QUICK_STOP_TRIPLET_LIMIT.md) pass at most
[six consecutive tests](https://rule30.computer/#circuits?demo=growth&mode=triplet&word=LIMIT&t=66).
Some four-bit inputs require seven.
Even if we replace the flags, the [23-site read window](QUICK_STOP_APERTURE.md)
cannot recover one arbitrary bit per eleven ticks during a long quiet run.

**[Watch two heads read the same stream](https://rule30.computer/#circuits?demo=growth&mode=reel&t=442).**
[Reel](FORWARD_LOOM_REEL.md) takes any finite input. Site 0 reads
a bit every 442 ticks. Site 442 reads it again one cycle later.
The entire word starts on the strip. A proof rules out appending
new letters while returning to this exact format. Combining
variable length with autonomous writes remains open.

**Can we keep the growing head beside the clock?** The current Binary queue
[moves past every fixed site](COMPASS_QUEUE_BINARY_DRIFT.md).
The first five reads above happen at 33, 201, 212, 218 and 231.
Lean proves that both ends escape on any periodic left background.
**A single returning signal is enough.** On the [Canal
background](WATCH_HEAD_CANAL_RETURN.md), a packet returns 41 sites
every 129 ticks. If the required strip is present at launch, the
clock misses a high by the next tick after arrival. The rest of
the computation can continue moving right.

**[Follow the packet through three stations](https://rule30.computer/#circuits?demo=growth&mode=qreturn&t=1168).**
A station is a fixed location in the clock strip. A relay happens
when the next station reconstructs the packet. Each receiving
station [recreates the four-bit marker](TEMPO_FIELD_CARRY_RONDO.md)
and shows a local one-symbol queue emptying. With the sender at
site 123, the packet appears at 82, 41 and 0 on ticks 1,297, 1,426
and 1,555. One tick later the clock at site 0 misses a high.
The [quiet input](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=3%2F0&t=1556)
keeps the clock in phase forever.

**Can the stations themselves store the queue?** [Two synchronized columns](WATCH_HEAD_CANAL_BETWEEN.md)
41 sites apart force every cell in between once they have run long enough.
Any independent data would need to interrupt that rhythm or use a different layout.

**Can the queue leave stations in its wake?** [Prepared runs
build new stations](WATCH_HEAD_CANAL_EXTENSION.md) on initially blank
cells and send a real return packet over them.
[Watch two blank blocks fill](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=BUILD&t=0)
before a return through 141 stations. During long appends,
the exact strip has to fall behind the Binary head for arbitrarily
many consecutive ticks. An intact strip only at a halt remains
possible. A [stationary queue](HIDDEN_TILE_IVY_RIM.md) already brings
live data to site 1 beside a clock at site 0. It stores up to two
symbols. The [three-bit register](HIDDEN_TILE_HOLLY_HOME.md) supports
all 16,777,216 functions on its eight states. It now returns to sites
4, 6 and 7 every 69,537 ticks. We can repeat these updates indefinitely
with a periodic supply of commands. Its capacity stays at three bits.

We can [align every command](COMPASS_QUEUE_BINARY_SYNCHRONY.md)
to one phase of any odd-period clock while preserving a chosen
number of leading raw bits. An example also shows why phase alone
can be misleading. [Beat](QUICK_STOP_BEAT.md) goes further on
a particular program. Two causal writes land at beats 2 and 14
of an eleven-tick clock. [Lead](WATCH_HEAD_CANAL_CHIME_LEAD.md)
permits an arbitrary prepared prefix. [Carol](TEMPO_FIELD_CARRY_CAROL.md)
repeats a test indefinitely on a restricted growing source.

[Capsule](FORWARD_LOOM_CAPSULE.md) sends a reserved pair from a
growing run. [Chime on an 11-tick clock](QUICK_STOP_CHIME.md)
responds to a generated pair after an initial pop. Its
[stream variant](QUICK_STOP_CHIME_STREAM.md) admits infinitely
many ordinary writes with perpetual silence. With a long payload
the positive alarm precedes completion of the marked append.

The [general Siren experiment](COMPASS_BELL_SEVEN_SOUND_CHORUS.md)
can feed a real generated bit to a 13-tick receiver for every marked
program. An external reader still has to choose the correct launch.
Even the entire moving half-row at that launch can appear earlier
at a false one. [Clave](TEMPO_FIELD_CARRY_CLAVE.md) gives a fixed
oscillator and an actual Siren flag for a restricted growing program.

[Logic](COMPASS_BELL_SEVEN_SOUND_LOGIC.md) connects one program switch
and two independent input switches to the same oscillator. With tape
`11`, changing just the program bit switches from a first break at 831
to an infinite quiet run. [Spindle](WATCH_HEAD_CANAL_SPINDLE.md)
detects generated marks on all 15 tapes of length at most three.
[Beacon](FORWARD_LOOM_BEACON.md) lets arbitrarily many separate jobs
reach a receiver. [Trace](QUICK_STOP_FREE_TRACE.md) recovers the result
of a different clock from any eleven consecutive readings after a break.

**Can a program trigger the alarm without a preset time?** Two
short programs now use the [same detector at site 0](Rule30/CompassBellApertureSevenSoundPortSenders.lean).
Both load the input by setting two or three starting bits.
[Duo](COMPASS_BELL_SEVEN_SOUND_DUO.md) detects an empty queue on
four tapes. [Needle](WATCH_HEAD_CANAL_NEEDLE.md) detects a one in
slot 1 on all seven tapes of length at most two. On [input `10`](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=118),
Needle misses at tick 82, consumes a generated zero at 94 and
reads the generated one at 118. The [clock first breaks at 1,065](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=1065).
Each of six separate one-cell changes blocks the alarm forever.

Try the same input `1` on both programs.
[Duo empties](https://rule30.computer/#circuits?demo=growth&mode=qduo&t=114)
and [Needle keeps writing](https://rule30.computer/#circuits?demo=growth&mode=qneedle&word=1&t=42).
The [whitepaper walkthrough](https://rule30.computer/rule30-computer.pdf#page=172)
follows both runs and explains the difference between detecting
an event and using an external reader to locate each command.

**Can the oscillator run forever?** Yes, for specific programs we can
prove it. Try two inputs to the [same three-slot program](FORWARD_LOOM_POCKET.md).
On [`10`](https://rule30.computer/#circuits?demo=growth&mode=qpocket&t=69592)
the program writes a bit, consumes it and empties the queue. Site 2
misses a high at tick 69,592. On
[`11`](https://rule30.computer/#circuits?demo=growth&mode=qpocket&word=11&t=69592)
the queue keeps being rewritten and the same column repeats forever.
[Lean checks both directions](Rule30/ForwardLoomPocketWatch.lean) for all
four two-bit inputs. The simulator shows a finite stretch of each orbit.
The initialization still makes room for specific test times.

**How long can a receiver wait?** A [period-13 oscillator](COMPASS_BELL_SEVEN_SOUND_PORT.md)
at site 0 can first miss a high at **any tick 25 + 13k**, or stay
on time forever. One initial bit arbitrarily far away can decide
between [a break](https://rule30.computer/#circuits?demo=growth&mode=qport&t=3431)
and [silence](https://rule30.computer/#circuits?demo=growth&mode=qport&word=2%2F0&t=3431).
[Set a delay](https://rule30.computer/#circuits?demo=growth&mode=qport&word=1500&t=19525)
and look for `0010` across sites −3 to 0. At site 0 alone, either `000` or two zeros nine ticks
apart suffice. [Lean verifies the shortest tests](Rule30/CompassBellApertureSevenSoundPortVertical.lean).
The sender still needs to deliver a signal from a general
computation whose stopping time is unknown.

**What can a fixed detector read?** [Three readings](HIDDEN_TILE_IVY_THREE.md)
of site 0 identify every marked child of the XOR register. Two
cannot do that, even on input `10`. A [different program](HIDDEN_TILE_IVY_CLOCK.md)
misses just two periodic comparisons after a new bit arrives.
[Median](FORWARD_LOOM_MEDIAN.md) compares the number of ones in two
fields through repeated tag passes, with a prepared final test.
[Fresh](QUICK_STOP_FREE_FRESH.md) tracks changing inputs to a quiet
period-11 receiver. [Arco](TEMPO_FIELD_CARRY_ARCO.md) shows how a
single edit at a moving test can change every later return.

**Can a program keep its own queue?** [Ivy](HIDDEN_TILE_IVY_FIFO.md)
updates a complete cyclic tag queue every 194,945 ticks, provided it
stays among four tapes (`ε`, `01`, `1`, `11`). A single edit can cancel
a write while preserving an earlier waiting bit. The capacity bound is
still two symbols. [Reserve](HIDDEN_TILE_IVY_RESERVE.md) periodically
restores one waiting symbol, so one input runs forever and another
empties. [Dilation](WATCH_HEAD_CANAL_DILATION.md) gives a
separate family with many distinct command times, a common physical
future from contact onward, and one prepared reference launch.
With [unary data](HIDDEN_TILE_IVY_COUNT.md) the peak queue length
grows with program size. Its length is compressed into the phase
and two bits. [Alto](TEMPO_FIELD_CARRY_ALTO.md) reads every mark
of a growing Chime run whose generated tail is periodic.

**Can the same detector work for different program lengths?** On
Ivy, [four fixed readings](HIDDEN_TILE_IVY_LANDING.md) of site 0 detect
an empty slot. A fifth gives a single report when the queue becomes
empty. The same five readings work when a generated one must wait
behind [arbitrarily many zeros](HIDDEN_TILE_IVY_GAP.md). The control
cycle holds the count in this example.

**[Follow a new bit to site 3](https://rule30.computer/#circuits?demo=growth&mode=qtrigger&t=98).**
In a different [three-slot program](QUICK_STOP_QUEUE.md), a 1 in
the second slot is the target. On input `1`, site 86 starts a write.
The new bit is read at site 176 at tick 98. An extra high completes
[`11101` at site 3](https://rule30.computer/#circuits?demo=growth&mode=qtrigger&t=648)
at tick 648. Flip just the new bit in a diagnostic copy and the
original rhythm lasts forever. The proof covers all seven inputs of
length at most two. On `11` the later marked read lies outside the
past light cone of the alarm. The earlier input matters there.

**[Test an oscillator that stays ready](https://rule30.computer/#circuits?demo=growth&mode=qfree&word=LIVE%2F1200&t=13200).**
This [receiver](QUICK_STOP_FREE.md) tests seven live cells every
eleven ticks. On `LIVE` it can wait forever. A single diagnostic
change on **any** trial triggers a break. On
[`LATE`](https://rule30.computer/#circuits?demo=growth&mode=qfree&t=1385)
the row triggers it on its own after 123 misses. Or
[pick a bar](https://rule30.computer/#circuits?demo=growth&mode=qchord&t=11098)
to select one of [67 first-break times](QUICK_STOP_CHORD.md) by changing
one starting cell. What remains is to make an arbitrary tag program
drive the receiver when it halts.

**[Choose any of 1,007 delays](https://rule30.computer/#circuits?demo=growth&mode=qchord&word=500&t=5505).**
The slider can change several starting cells. With 500 misses,
the gold column at site 20 first shows `11100` at tick 5,505.
[Advance 27 ticks](https://rule30.computer/#circuits?demo=growth&mode=qchord&word=500&t=5532)
to see the purple column at site 3 complete `11101`. Neither
column regains its eleven-tick rhythm.

**[Try a second visit](https://rule30.computer/#circuits?demo=growth&mode=qfour&t=204).**
On `01`, the first test misses. A write at tick 4 supplies a new
head at tick 204. Site 3 breaks at tick 1,616. On
[`010`](https://rule30.computer/#circuits?demo=growth&mode=qfour&word=010&t=844)
the source writes forever. The waiting clock becomes insensitive
to later data by tick 264 on that input. The [same two-slot table](QUICK_STOP_FOUR.md)
works on all tapes through length three.

**[Try the third visit](https://rule30.computer/#circuits?demo=growth&mode=qbinary&t=157).**
On `0001` the marked slot skips two zeros. A write at tick 21
supplies a 1 at tick 157. Site 3 breaks at tick 1,319. On
[`0100`](https://rule30.computer/#circuits?demo=growth&mode=qbinary&word=0100&t=169)
the earlier writer supplies that 1. In either case, flipping the
writer or the returning bit keeps site 3 on its rhythm forever.
The [binary encoding](QUICK_STOP_BINARY.md) covers 13 inputs,
including [a queue that keeps writing](https://rule30.computer/#circuits?demo=growth&mode=qbinary&word=01000&t=1593).
These experiments detect a marked command. They leave open whether
the same detector can respond after arbitrarily many missed visits.

**[Can we start watching late?](FORWARD_LOOM_QUARTET.md)**
For the covered Flare exhaustion programs, a fixed test checks
sites −11, −8, −7 and −1 on the current row. Watch it
[first fire](https://rule30.computer/#circuits?demo=growth&mode=qpocket&t=69597)
and [fire again](https://rule30.computer/#circuits?demo=growth&mode=qpocket&t=69599).
The alarm recurs infinitely often on a halt and never on a nonhalt.
Alternatively, compare [sites 1 and 2](FORWARD_LOOM_ECHO.md) with
the same pair eleven ticks earlier.

You can also [AND sites 0 and 2](FORWARD_LOOM_CHORUS.md) into a
single bit per row. Starting at tick zero, watch for `0100` to
catch the first missed high. Starting at any tick, check the last
five bits against the eleven allowed windows. A halt guarantees
another violation, even if you missed the first one.

**[Watch a generated queue run out](FORWARD_LOOM_DRUM.md).**
A 20-slot program drives an oscillator at site 0. Two header bits
decide whether it stops. The payload affects how many blank records
it writes. Each extra record delays the alarm by 1,401 ticks.
In a [separate memory experiment](HIDDEN_TILE_WILLOW.md), two
successive writes must both supply a high for site 0 to break.

**[Hear newly written marks forever](QUICK_CHIME.md).**
On another program the detector tests 277 fixed offsets in the
history of site −8,720. Its signal arrives 8,127 ticks after each
marked contact. The two [Chime](TEMPO_FIELD_CARRY_CHIME.md)
inputs differ at just one cell. One gives an infinite series of
reports, the other permanent silence. Both source tapes grow.

On the [two-contact oscillator](TEMPO_FIELD_CARRY_LILT.md),
the [Echo test](TEMPO_FIELD_CARRY_ECHO.md) compares up to four
eleven-bit windows from one column. It detects every marked reply
613 ticks after the second contact on the uncut Peal installation.
The fixed-tail encoding preserves all replies through a chosen
margin and the existence of a report over the infinite run.

**[Try four readings of one column](https://rule30.computer/#circuits?demo=ping&word=1&t=755333).**
At site −8,720 look for two highs 298,442 and 150,014 ticks ago
and two lows 793 ticks ago and now. Two extra samples catch
[consecutive marks](https://rule30.computer/#circuits?demo=ping&word=1&size=6&t=904554)
on the Peal code. A fixed external comparison still performs the
[test](TEMPO_FIELD_CARRY_PING.md). The two Queue contacts and
their returning value evolve inside Rule 30. The browser joins
recorded turns by reading the returned bit from the same column.

[Duet](TEMPO_FIELD_CARRY_DUET.md) applies this test to a conversion
of every sparse 14-slot input. The setup counts the two populations
separately. Rule 30 checks the paired digits. The uncut western
background can still depend on the input.
[Coda](TEMPO_FIELD_CARRY_CODA.md) places the paired computation
between fixed periodic backgrounds. Five readings of one column
distinguish an onset from the transition into the final periodic
region. The number of extra turns is chosen at initialization.
[Trill](TEMPO_FIELD_CARRY_TRILL.md) follows the final marker on
the same orbit. A moving reader keeps tracking generated pairs
indefinitely. This reader follows the periodic suffix and does
not reconstruct a growing tape.

We also [classified all 1,024 ten-bit prefixes](QUICK_STOP_FREE_MAP.md)
at the site-3 receiver. Exactly one forces permanent waiting, 462
force a break and 561 admit both outcomes depending on later bits.
Five successive readings at [site 20](QUICK_STOP_FREE_LEAD.md)
predict the first break at site 3 either 27 or 35 ticks ahead.
[Site 20 itself never regains period eleven](QUICK_STOP_FREE_TWENTY.md).
After three misses, [only two successful operands remain](QUICK_STOP_FREE_WAVE.md).
[Every shorter delay is possible](QUICK_STOP_FREE_SPAN.md) once
one long delay is known. Lean and the packed replay cover all
1,007 choices from tick 32 to tick 11,098 in steps of eleven.
The setup chooses the delay. [Arbitrary delays are possible exactly
when a single initial bit arbitrarily far away can determine whether
the clock ever breaks](QUICK_STOP_FREE_BOUNDARY.md). This equivalence
leaves both questions open.
[An equivalent backward search](QUICK_STOP_FREE_PAST.md) asks
for one break with an infinite ready past. There are two
possible final operands, 39 and 125.

**[A generated child controls the next writer](HIDDEN_TILE_TWIG.md).**
Every 23,509 ticks a Boolean function combines the last two
physical results. XOR repeats 110 indefinitely with periodic tails.
In a version with a prepared ending, changing any one occupied
child or its writer prevents the eventual site-zero alarm.
The Twig repetition itself travels west.

**[Return two bits to the same sites](HIDDEN_TILE_IVY.md).**
Ivy brings the register back to sites 4 and 7 every 194,945
ticks. Each instruction can implement any of the 256 maps on
two bits. Each ultimately periodic program has fixed backgrounds
shared by all four starting states. The clocked readout gives
finite-state feedback. A general tag halt still has to reach a
local alarm.

**[Read each generated bit at one physical site](HIDDEN_TILE_IVY_ALARM.md).**
Shift the whole register so the observer sits at site zero.
The same vertical word identifies every occupied child without
knowing the turn number. The word spans 42,165 ticks. Under XOR
changing an occupied writer or child changes infinitely many
later reports. Each round still starts a singleton.

**[Distinguish a real marked command from an identical decoy](FORWARD_LOOM_SIEVE.md).**
On a 24-slot table the mark can follow arbitrarily many full
division passes. An identical payload between commands can be
misleading. A separate physical comparison of the two bit fields
guards the clock. The installation still prepares a candidate time.
[Toll](FORWARD_LOOM_TOLL.md) routes exponentially many different
arrival times to the same transfer site and tick at each length.
[Anchor](FORWARD_LOOM_ANCHOR.md) fixes both preparation durations
per length. The candidate command index and the prepared arrival
path still depend on this program.

**[Change the first marked command at the same input length](WATCH_HEAD_CANAL_BARS.md).**
Each active flag causes two extra writes that the next generation
reads. With b flags there are b+1 possible first marked command
indices and 2ᵇ different first missing pulses at the site-2 clock.
The preparation still aligns a particular contact.

**[Compare two populations at site zero](FORWARD_LOOM_MIRROR.md).**
With two equal-length bit fields, the initializer copies individual
bits into fixed locations. In Rule 30 each matching pair adds a
delay. Unequal totals break a 101-tick rhythm. The more general
construction reduces a nonregular 14-slot tag language to this
comparison. It does not simulate the successive sweeps directly.

**[Empty a queue after repeated halving](COMPASS_BELL_SEVEN_SOUND_CENSUS.md).**
An eight-command program empties exactly when the number of set bits
plus two is a power of two. A real empty state breaks a 13-tick
oscillator. The command limit now depends only on the input length.
A separate Boolean circuit in Rule 30 filters false empty readings.
The installer still targets one contact and uses the parity of the
input suffix.
[Relay](COMPASS_BELL_SEVEN_SOUND_RELAY.md) feeds a generated
mark through arbitrarily many literal parity controls on another
period-13 installation.

**[Break a clock permanently](https://rule30.computer/#circuits?demo=growth&mode=qstop&t=1009).**
A different [six-slot program](QUICK_STOP.md) copies its flags before
testing them. The first positive flag breaks the rhythm at site 5.
Every later 32-tick window contains a disagreement eleven ticks
apart. On [`0000`](https://rule30.computer/#circuits?demo=growth&mode=qstop&word=0000&t=1166)
the oscillator keeps going forever. This experiment detects a mark.
The queue grows on both outcomes.

**[Watch a local oscillator miss a beat](https://rule30.computer/#circuits?demo=growth&mode=qpanel&t=325).**
Site 0 is the origin. Two cells to its right, [site 2](COMPASS_QUEUE_FLARE_HEARTBEAT.md)
repeats `01111011111` while waiting. On [Panel](COMPASS_QUEUE_FLARE_PANEL.md)
input `10`, it reads 1 at tick 314. Eleven ticks later the expected
1 is missing. This first break is also the first pair of consecutive
zeros. On [`0011`](https://rule30.computer/#circuits?demo=growth&mode=qpanel&word=0011&t=1836)
the cycle continues forever.
The [Lean proof](Rule30/CompassQueueFlareColumnPrograms.lean)
covers every tape for this program. The fixed location matters.
On the original Queue encoding [even a whole movie of a collision](COOK.md)
recurs somewhere on every other input to the same program.

* [Read every test at one cell](https://rule30.computer/#circuits?demo=growth&mode=qislands&t=2718).
  In [Islands](QUICK_ISLANDS_SIGNAL.md), site 1 sends `11100` followed
  by the answer. A flip at site 7 reverses only the later answer bits.
* [Compare two strings](https://rule30.computer/#circuits?demo=growth&mode=qmatch&t=18078).
  After three generations of copying, the [ten-phase system](QUICK_ISLANDS_GROVE.md)
  reports the first mismatch and keeps testing the running parity.
* [Feed a second Queue](https://rule30.computer/#circuits?demo=growth&mode=qspruce&t=6255).
  [Spruce](HIDDEN_TILE_SPRUCE_ALARM.md) gives a fixed alarm for two
  stages. [Cedar](HIDDEN_TILE_CEDAR.md) reuses a generated bit
  forever at a moving window.
* [Run the external reader](https://rule30.computer/#circuits?demo=growth&mode=qreader&t=2305).
  Follow its unbounded counter through a write and a later read.
* Compare [a genuine marked opening](https://rule30.computer/#circuits?demo=growth&mode=qalias&word=01&t=180224)
  with [a false positive](https://rule30.computer/#circuits?demo=growth&mode=qalias&t=409600).
  Three moving taps show `001` on both inputs.
* [Choose the first report with one bit](https://rule30.computer/#circuits?demo=growth&mode=qcut&t=4615)
  or [watch a list get rewritten three times](https://rule30.computer/#circuits?demo=growth&mode=qgrove&t=26923).
  Both versions use the same two-tick test.

**[Follow a written bit to the alarm](https://rule30.computer/#circuits?demo=growth&mode=qrunway&t=27326).**
The Queue program cycles through “append 1” and “append nothing”.
Each instruction consumes a bit. Only a one triggers an append.
We want to detect a one on the second instruction. With the input
`10`, the first visit misses. The next visit reads a one produced
by two rounds of writing. Sixteen fixed cells report at tick 27,326.
[Switch four program cells](https://rule30.computer/#circuits?demo=growth&mode=qendless&t=4914)
and the same input keeps producing new letters forever in a silent loop.
The [proof](COMPASS_QUEUE_FLARE_RUNWAY_LIVE.md) covers both programs
on all seven inputs up to length two.
[Prepend any number of `00` pairs](COMPASS_QUEUE_FLARE_RUNWAY_ZERO.md)
to postpone the test. The fixed detector keeps checking throughout
the delay. The proof's moving reader changes its calibration once.

A [second installation](WATCH_HEAD_CANAL_RUNWAY.md) sends the four
positive cases of the original program back to the same two cells
at the origin, in order. The [animation](https://rule30.computer/#circuits?demo=growth&mode=qcanopy&t=33533)
shows the launch. Lean and [full scans](WATCH_HEAD_CANAL_RUNWAY_FULL.md)
check the receiver more than four million ticks later. All nine
single edits tested on separate copies suppress the report. Two
edits together can [bring it back](https://rule30.computer/#circuits?demo=growth&mode=qrestore&t=33415),
even when the original last command no longer parses. This is why
we also check the source computation on each ordinary run.

**[Try the growing queue](https://rule30.computer/#circuits?demo=growth&mode=qgrow&t=63810).**
On `10`, the first command writes a one. That one writes its own child,
which reaches the marked instruction at tick 63,810. The first `01`
at absolute sites 0 and 1 follows at tick **8,297,001**. On `00` the
queue empties. On `01` and `11` it grows forever without a mark. All
three negative inputs stay silent. The [proof](WATCH_HEAD_CANAL_LANE_GROWTH.md)
covers four inputs and one prepared opportunity for the positive mark.
The growing cases lock early, before the long write completes.

[One command per Rule 30 tick](WATCH_HEAD_CANAL_BEAT.md) now works
on a restricted 36-phase family. At each live visit to phase 15,
site 1 is the head bit. The first stationary pair `01` at sites
0 and 1 reports the first marked command at that exact tick.
The installation uses a known formula for candidate positions.
The proof covers unbounded input sizes and infinite silent runs.

[In a separate two-generation experiment](WATCH_HEAD_CANAL_DOCK_SEED.md),
the alarm is a fifteen-cell word. On `10` a generated one at tick 818 writes the child that trips
the detector at 7,090. The proof covers all inputs of length at
most two. The plain detector gives a false alarm on `000`.
A second local test rejects that occurrence. Keeping it reliable
for arbitrarily many trials is open.

[Borrow](COMPASS_BELL_CREST_BORROW.md) makes arbitrarily many
generated heads individually necessary for one physical report.
[Swap](COMPASS_BELL_CREST_SWAP.md) shows how substituting a single
head in a diagnostic run changes all later passes. These are
restricted comparison programs with a known final test. For a
general Queue return the [tap geometry](WATCH_HEAD_CANAL_SPEED.md)
and [fastest packet](WATCH_HEAD_CANAL_FRONTIER.md) constrain how
quickly a generated bit can affect a fixed detector.

[Span](COMPASS_QUEUE_FLARE_SPAN.md) carries a generated signal
an arbitrary distance. [Drum](HIDDEN_TILE_DRUM.md) can wait through
arbitrarily many misses. With its western field protected through site
24, [every Fast Queue clock triggers Drum](HIDDEN_TILE_DRUM_DECISION.md),
including clocks that never encounter a mark.
The [return-time bound](WATCH_HEAD_CANAL_REVERSE.md) shows why a
universal alarm using the standard Canal wall needs room for a
long delay if it depends on the marked tap.

[Reed](HIDDEN_TILE_REED.md) stores a first input in site 0, then
stores the second input in that same cell. The second positive
report comes from a newly written Queue head. The reset comes from
a pulse in the initial row. Without it the first value persists.
[Birch](HIDDEN_TILE_BIRCH.md) reuses that receiver for any finite
list of jobs or a prescribed repeating sequence. Making one result
select the next job remains open.

**Can a detector keep listening?** On a [family of Relay inputs](COMPASS_QUEUE_FLARE_CUT.md)
the four cells at 7 through 10 show `1100` on the first successful
trial. Flip the last cell on any miss in a separate copy and it
reports immediately. There can be infinitely many real misses.
[See the trial times](https://rule30.computer/rule30-computer.pdf#page=165).

## Which bits actually cause an alarm?

A cyclic tag program pops one bit, appends the current instruction's
word if that bit was one, then rotates to the next instruction.
In these experiments the event to signal is a one at a designated
instruction. An empty queue is silent.

| Run the experiment | What to try |
| --- | --- |
| [Two reports in one window](https://rule30.computer/#circuits?demo=growth&mode=qduet&t=2936) | On `11` the same thirteen cells report at ticks 221 and 2,936. Try `11/1` and `11/3` to remove either report. |
| [A mark stored forever](https://rule30.computer/#circuits?demo=growth&mode=qmast&t=3733) | On `G/01` a generated head turns on a permanent signal. Flip the head to keep the receiver silent. |
| [A grandchild triggers a fixed alarm](https://rule30.computer/#circuits?demo=growth&mode=qrunway&t=27326) | Trace `10` through two generations. One fixed detector covers every input of length zero, one or two. |
| [A four-cell program change](https://rule30.computer/#circuits?demo=growth&mode=qendless&t=4914) | On `10` the new program alternates `10` and `010` forever. The detector stays silent. Try `1` for a mark. |
| [Four triggers, one two-cell alarm](https://rule30.computer/#circuits?demo=growth&mode=qcanopy&t=33533) | Preview the start of a long return. The first `01` at the origin has four possible dates, all verified by Lean and full scans. |
| [Two changes bring the signal back](https://rule30.computer/#circuits?demo=growth&mode=qrestore&t=33415) | Change two cells on `10`. Each edit by itself stops the packet. Together they restore a report without a valid marked command at the old launch. |
| [A growing queue](https://rule30.computer/#circuits?demo=growth&mode=qgrow&t=63810) | On `10` a generated one writes the marked child. Compare `01` and `11`. Both grow forever while the detector remains silent. |
| [A packet sent home](https://rule30.computer/#circuits?demo=growth&mode=qlane&t=63834) | Follow the first three of 63,823 hops. Flip one cell four ticks before the child reaches the station. |
| [Two tries at one instruction](https://rule30.computer/#circuits?demo=growth&mode=qretry&t=790) | Flip a generated head on `2/01`. The moving 22-cell reader stays silent. The fixed alarm arrives 77 ticks late. |
| [A register with four commands](https://rule30.computer/#circuits?demo=growth&mode=btwist&t=84) | Try `IX`. Flip the bit generated during I and watch X consume the new value. |
| [Trigger a written one](https://rule30.computer/#circuits?demo=growth&mode=qecho&word=10000&t=2490370) | Change one generated bit after the write. Follow it through the second miss to the third trial. |
| [Label a Queue tap](https://rule30.computer/#circuits?demo=growth&mode=qdock&t=33202) | Read the inverted head on site 0. Compare two input letters reaching the same detector. |
| [One tick per command](https://rule30.computer/#circuits?demo=growth&mode=qbeat&t=24782) | Inspect the actual head one tick early, then compare `1/1` with `0/1`. |
| [Shut the gate](https://rule30.computer/#circuits?demo=growth&mode=qgap&t=3) | Move the deadline onto an arriving one. Watch what that does to later requests. |
| [Pick any three-input function](https://rule30.computer/#circuits?demo=growth&mode=bocto&t=549) | Watch the three control bits move left. Change e8 for majority to 96 for parity. |
| [Redirect a generated choice](https://rule30.computer/#circuits?demo=growth&mode=bquint&t=443) | Flip a computed XOR to select a fifth outcome. |
| [Store a moving bit](https://rule30.computer/#circuits?demo=growth&mode=rrail&t=272) | Write a one at tick 272. Follow it ten sites left every 68 ticks. |
| [Follow 130 visits](https://rule30.computer/#circuits?demo=growth&mode=qpace&t=60577) | Each command takes 13 ticks. Site 2 holds the marked head a tick before the alarm. Compare the [variable schedule](https://rule30.computer/#circuits?demo=growth&mode=qsplit&t=5236). |
| [Change a generated record](https://rule30.computer/#circuits?demo=growth&mode=qswap&t=98) | Flip the bit to make a valid zero tape. The next command empties at tick 146 instead of 114. |
| [One head, two histories](https://rule30.computer/#circuits?demo=growth&mode=qchild&t=98) | A high cell can outlive the queue. Compare with [two tapes that append the same zero](https://rule30.computer/#circuits?demo=growth&mode=qdirect&t=514). |
| [Intercept a letter](https://rule30.computer/#circuits?demo=growth&mode=qsync&t=5000) | Change an input copy along its rightward path to the detector. |
| [Read the head itself](https://rule30.computer/#circuits?demo=growth&mode=bglimpse&t=598) | A bit at site 17 reaches the detector through its complement. Flip either stage and the report reverses. |
| [Use a collision result](https://rule30.computer/#circuits?demo=growth&mode=bselect&t=5901) | The distant inputs have just computed equality. Flip only that new cell before a second gate reads it. |
| [Program the next gate](https://rule30.computer/#circuits?demo=growth&mode=bpair&t=5956) | Choose any of 16 tables on implication and equality. Three of the four operand pairs occur naturally. |
| [Queue half adder](https://rule30.computer/#circuits?demo=growth&mode=qsum&t=20) | Use the sum and carry as the starting state of a program. Compare `11/ssss` with `10/scms`. |
| [Three Queue taps](https://rule30.computer/#circuits?demo=growth&mode=qthree&t=23) | Apply six swaps to a three-bit test. Only 010 produces a report. |
| [First of two heads](https://rule30.computer/#circuits?demo=growth&mode=qpriority&t=54) | Flip the later tap. On `001` the report disappears. On `101` the earlier mark still wins. |
| [Read after a write](https://rule30.computer/#circuits?demo=growth&mode=qcopy&t=6578) | Flip the generated bit. The read changes, yet the packet still arrives at tick 55,509. The earlier decision caused it. |

See the [circuit directory](guide/circuits.md) for travelling signals,
timing guards and the other experiments.

## Can Rule 30 run a two-counter machine?

[Watch X and Y control a halt](https://rule30.computer/#circuits?demo=counters&mode=joint&x=3&y=0&t=10).
Step from tick 10 to tick 11. Sites 5 through 8 show `1101` when X
started positive and Y was zero. Flip either signal to see which
cell was decisive. [A second layout](https://rule30.computer/#circuits?demo=counters&mode=early&x=13&y=0&t=7)
uses five sites and reports four ticks earlier.

For every program with [at most six labels including HALT](TWO_COLUMN_TRANSFER.md),
a finite input and a fixed detector suffice for arbitrary natural
starting counters. [Larger examples](TWO_AFFINE.md) support live
branches under restrictions on the register updates. The
[proof index](https://rule30.computer/#proof?route=counters) and
[research guide](TWO_COUNTER.md) explain what remains open.

## Can two changed cells compare numbers?

[Yes, on one fixed repeating background](WATCH_HEAD_CANAL_COMPARE.md).
[Run the experiment](https://rule30.computer/#circuits?demo=growth&mode=qcompare&t=46).
Move one defect by 533 sites per unit of m and the other by 533 sites
per unit of n. Their offsets choose equality, inequality or greater-than.
Sites 0 and 1 first show `01` exactly on true comparisons. A false
result stays silent forever. The detector has no clock input or
closing time. Applying this to the [Rise program](COMPASS_BELL_CREST_RISE.md)
uses the two counts of input steps and loses their order.

[Split](WATCH_HEAD_CANAL_SPLIT.md) uses these two positions for a
36-command cyclic tag program. On every live visit to command 15,
site 2 holds the actual queue head one tick before the corresponding
readout. An external schedule aligns the two traces. The stationary
detector runs continuously, including between those observations.
The valid tapes encode a comparison, so this is a restricted program.

[Pace](COMPASS_BELL_CREST_GRID_PACE.md) uses two changed cells with
**exactly 13 ticks per binary command**. The 36-phase source has
padding to align the two clocks. On each live visit to phase 15,
site 2 gives the head at offset 10. At offset 11 the detector shows
`01` exactly on a mark. It never reports earlier. This is a second
restricted comparison family with a permanent silent case.

[Sync](WATCH_HEAD_CANAL_SYNC.md) handles any number of independent
letters in a two-phase program. The first success can occur after
any number of misses. Six stationary sites give the decision at the
start of each reached phase-one test. The input positions encode
the spacing between tests. Each signal is a copy of an original bit.

[Dock](WATCH_HEAD_CANAL_DOCK.md) brings the actual moving Queue taps
to one stationary detector. On `1a0b0c` followed by any number of
zeros, the detector tests a, b and c in turn until the first one.
Each letter changes exactly one initial cell. All three are original
letters. [Twenty-three adjacent cells](WATCH_HEAD_CANAL_DOCK_TAG.md)
identify which of the three commands is being read without timing
or size information. The [Rejoin experiment](COMPASS_QUEUE_FLARE_REJOIN.md) reaches
a generated head after two writes, using prepared alignment.

[Series](COMPASS_BELL_CREST_GRID_SERIES.md) extends the 13-tick
clock to arbitrarily many selected comparisons against a common
threshold. An earlier occupied position decides the eventual
verdict. A [reusable carry](HIDDEN_TILE_BUFFER_CLEAR.md) explores
how a later operation can clear or regenerate a decision.

## How much can the machine recognize?

* **Queue.** [Three independent inputs](WATCH_HEAD_CANAL_TRIPLE.md)
  occupy three sites. [Cadence](WATCH_HEAD_CANAL_CADENCE.md)
  allows arbitrarily many nonempty writes before the first generated
  mark. The sender decides at tick 180. Distance delays delivery
  until the marked command. A different
  [Relay construction](FORWARD_LOOM_RELAY_PROBE.md) uses the
  actual Queue on every tape. A
  preselected contact and a prepared register still do part of the work.
* **Sparse tag.** [Run the 14-phase program](https://rule30.computer/#circuits?demo=growth&mode=sparse&t=29784).
  Every finite tape has the correct alarm verdict. No finite automaton
  reading the original input once can decide all outcomes. A second
  [linear-space implementation](SPARSE_TAG_SHARED.md) uses the
  alarm's own input packets for an independent frame reader.
* **Bell.** [Climb](COMPASS_BELL_CREST_CLIMB.md) gives a two-cell
  alarm on every tape of a different 14-phase table. Some queues
  grow exponentially before a first mark. Others of the same length
  grow forever in silence. The installer prepares pairs of digits.
  Rule 30 tests them. This program is still decidable.


## Reading guide

The [whitepaper](https://rule30.computer/rule30-computer.pdf) opens with
the [proof standard](https://rule30.computer/rule30-computer.pdf#page=2)
and a [chapter index](https://rule30.computer/rule30-computer.pdf#page=3).
The guides below follow the same order.

| Guide | What to explore | PDF |
| --- | --- | ---: |
| [I. Programs and finite control](guide/programs.md) | Print seven characters, evaluate formulas and run a four-state automaton. | [5](https://rule30.computer/rule30-computer.pdf#page=5) |
| [II. Signals and feedback](guide/signals.md) | Follow a bit across the row and back to the gate that wrote it. | [16](https://rule30.computer/rule30-computer.pdf#page=16) |
| [III. Memory and writes](guide/memory.md) | See a stored answer choose the next address. | [29](https://rule30.computer/rule30-computer.pdf#page=29) |
| [IV. Timing and arithmetic](guide/timing.md) | Use delays to count, test for zero and compare two lengths. | [49](https://rule30.computer/rule30-computer.pdf#page=49) |
| [V. Growing storage](guide/storage.md) | Recover old records after a reset and watch a growing word trigger a stop signal. | [75](https://rule30.computer/rule30-computer.pdf#page=75) |
| [VI. Scans and transformations](guide/scans.md) | Add numbers of any width and follow cyclic tag programs. | [113](https://rule30.computer/rule30-computer.pdf#page=113) |
| [VII. Paths to universality](guide/universality.md) | Read the universality proof, compare six approaches and see the limits on halt signals. | [176](https://rule30.computer/rule30-computer.pdf#page=176) |

<a name="what-is-proved"></a>

[Browse the circuit directory](guide/circuits.md) ·
[What is proved](guide/proofs.md) ·
[Research plan](PROOF_PLAN.md)

## Quick start

[Open the simulator](https://rule30.computer/) or extract the
[offline lab](https://rule30.computer/rule30-lab.zip) and open the HTML
file. To run from a checkout, serve the site at [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

[Build and verify](guide/build.md) · [Search for circuits](guide/search.md) ·
[Audit the Lean proofs](tests/Audit.lean) · [Rebuild the paper and recording](paper/README.md)
