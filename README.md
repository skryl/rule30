# Rule 30 Programmable Computer

**[Run the simulator](https://rule30.computer/)** ·
**[Explore the circuits](https://rule30.computer/#circuits)** ·
**[Watch the recording](https://rule30.computer/rule30-demo.mp4)** ·
**[Whitepaper (94-page PDF)](https://rule30.computer/rule30-computer.pdf)** ·
**[Offline lab (ZIP)](https://rule30.computer/rule30-lab.zip)**

One row of black and white cells spells **RULE 30** in 56 instructions.
The row holds both the program and its two input bits. At every tick, each
cell applies the same rule, `left XOR (center OR right)`. The simulator reads
one output bit per instruction. It never writes the next instruction or
feeds the answer back into the row.

[![Screen recording of the computer spelling RULE 30 one bit at a time. Click for the full video.](docs/rule30-demo.gif)](https://rule30.computer/rule30-demo.mp4)

[Step through all 16 instructions](https://rule30.computer/#instructions) ·
[Universality checklist](https://rule30.computer/#proof) ·
[Build and run locally](#quick-start) ·
[Inspect the Lean proofs](#what-is-proved)

The whitepaper opens with the [universality goal](https://rule30.computer/rule30-computer.pdf#page=2).
Use its [reading guide](https://rule30.computer/rule30-computer.pdf#page=3)
to jump to a gate, memory experiment or proof. The last four pages cover
[proven limits](https://rule30.computer/rule30-computer.pdf#page=91),
[five routes to universality](https://rule30.computer/rule30-computer.pdf#page=92)
and the [remaining proof obligations](https://rule30.computer/rule30-computer.pdf#page=94).

## Latest findings

**Turing universality is open.** The [proof plan](PROOF_PLAN.md) asks
for a single program that can choose which stored data to use, compute
an update and repeat on growing memory. The examples below address
different parts of that task on separate Rule 30 orbits.

**[A stored decision selects a transfer](https://rule30.computer/rule30-computer.pdf#page=81).**
A [2,270-tick loop](QUAD_SHUTTLE.md) stores a bit, resets every cell
to its left, reloads the bit and uses it to control a NOR. The answer
becomes the next stored bit. These steps repeat indefinitely. On the
first choice, the circuit takes the complement of A or B according
to the NOR of two other inputs. We still need to identify the later
operands as logical records chosen by the computation.
[Follow the record home](https://rule30.computer/#circuits?demo=growth&mode=shuttle&t=1459).
The input `0010` selects B. Flip the record in a diagnostic copy to
see A take its place.

**[A reader reaches past the visible registers](https://rule30.computer/rule30-computer.pdf#page=82).**
After one write and after three writes, the first 156 cells agree.
The [same reader](WATCH_RAY.md) can tell the two histories apart.
One run first reports at tick 60,083. The other stays silent forever.
For any depth we can find and distinguish two histories that agree
that far. We prepare the reader for the pair before the run. Getting
the running machine to choose where to read remains open.
[Compare the two visits](https://rule30.computer/#circuits?demo=growth&mode=rayread&t=871).
Change **Visit** from 1 to 3 to see the corresponding read at tick
2,367. The two cells change from `00` to `01`.

| New replay | What to watch |
| --- | --- |
| [A distant control](https://rule30.computer/#circuits?demo=growth&mode=ribbon&t=808) | A [Toffoli gate](COMPASS_RIBBON.md) uses an input from site 750. Two saved bits return in time to use the result one tick later. |
| [A 54-tick instruction set](https://rule30.computer/#circuits?demo=growth&mode=mxprogram&t=101) | [Sample, emit and clear](QUICK_MIXER.md) operate on two copies of a bit. Try `SECESE/110`. |
| [A permanent alarm](https://rule30.computer/#circuits?demo=growth&mode=mxloop&t=246) | A register keeps the OR of its initial bit and the samples so far. After its first positive sample a five-cell alarm repeats every 108 ticks. |
| [Thirty first reports](https://rule30.computer/#circuits?demo=growth&mode=mxalarm&t=3233) | [Change a single input cell](QUICK_ARRIVAL.md) to advance the first alarm by a chosen number of slots. |

**[Four answers come back after resets](https://rule30.computer/#circuits?demo=growth&mode=cascade&t=78336).**
Start with `11`. A gate writes an answer, its flag resets, and a later
instruction recovers the answer from the evolving row. It then feeds
another gate. Select **Write**, **Read** or **Gate** to inspect each
transfer. The rightmost occupied site was 62 at initialization.
All four records lie in space that started blank.

| Write site | Tick stored | Tick read at site 7 | Next gate at site 1 |
| ---: | ---: | ---: | ---: |
| 1,625 | 7,616 | 15,776 | 20,136 |
| 2,169 | 22,304 | 33,728 | 37,816 |
| 2,441 | 40,256 | 51,408 | 57,400 |
| 2,985 | 60,384 | 75,072 | 78,072 |

[Clear only the first record](https://rule30.computer/#circuits?demo=growth&mode=cascade&flip=1&t=78336)
in a diagnostic copy. The reads change from `0101` to `1010` and the
report at 78,336 disappears. The [proof](QUAD_COMMAND_RELAY.md)
establishes four transfers in the first cycle for all four ordinary
inputs. The controller repeats forever. Carrying out this sequence of
transfers for an unbounded number of cycles remains open.

**[A stored bit survives both register resets](https://rule30.computer/#circuits?demo=growth&mode=vault&t=1496).**
In another layout the same 42 cells relative to the moving register
return to a fixed pattern. A [side bit](WATCH_VAULT.md) survives,
enters the next AND and receives its complement. This loop can repeat
indefinitely with a fixed amount of working memory. A universal
construction still needs the ability to use growing memory.

| Try the other circuits | What the run establishes |
| --- | --- |
| [Eight instructions](https://rule30.computer/#circuits?demo=growth&mode=quadops&t=4352) | A stationary gate reads the flag and the changing word every 272 ticks. |
| [Forty locations](https://rule30.computer/#circuits?demo=growth&mode=quadlag&flip=1&t=15232) | Choose one site to clear. Its index determines the first changed read. |
| [One stored bit](https://rule30.computer/#circuits?demo=growth&mode=quadrecall&t=3816) | Twelve intervening reads leave an earlier result recoverable. |
| [Two records](https://rule30.computer/#circuits?demo=growth&mode=quadpair&t=18504) | The pair supplies five gates after two resets. |
| [NAND by speed](https://rule30.computer/#circuits?demo=growth&mode=speednand&t=630) | The countdown determines the bit for the next stage. |
| [Wait for NAND](https://rule30.computer/#circuits?demo=growth&mode=cues&t=4) | The four inputs have four different delays. |
| [A NOR loop](https://rule30.computer/#circuits?demo=growth&mode=sampler&t=108) | A [stationary register](QUICK_SAMPLE.md) samples site 10 every 54 ticks. The first two operands are independent. |
| [Send a bit home](https://rule30.computer/#circuits?demo=growth&mode=journey&t=15900) | A [sequence of trips](COMPASS_TRIP.md) returns its result to site 149. |
| [Lasting influence](https://rule30.computer/#circuits?demo=growth&mode=lasting&t=234) | Every twelve samples contain a [copy and a complement](COMPASS_PHASE.md) of one initial bit. |

**[Run a four-state automaton](https://rule30.computer/#circuits?demo=growth&mode=dfa&t=18390).**
The example recognizes words containing `101`. Try
[`00101`](https://rule30.computer/#circuits?demo=growth&mode=dfa&t=15350)
and [`00100`](https://rule30.computer/#circuits?demo=growth&mode=dfa&word=00100&t=15350).
The last letter takes the first run to state 3 and the second to state 0.
A final test gives the decision at site 4. Change the transition tables
to [test binary divisibility by three](https://rule30.computer/#circuits?demo=growth&mode=dfa&word=0213%2F1023%2F1%2F110&t=12310).

The [compiler](DUET_CLOCK.md) handles **every four-state deterministic
automaton** and arbitrary finite words. The initial row contains one
action per letter. Each action writes both inputs of the next, in
3,040 ticks. The two periodic backgrounds are fixed. A second version
[proves first detection or permanent silence](Rule30/DuetAutomaton.lean#L98).
An AVX-512 replay verified all 256 transitions on all four input states.

| Experiment | What to watch |
| --- | --- |
| [Six gates in three steps](https://rule30.computer/#circuits?demo=growth&mode=duetgates&t=3190) | AND and XOR write the next q and r simultaneously. |
| [Indefinite feedback](https://rule30.computer/#circuits?demo=growth&mode=duetloop&t=3310) | A shorter program repeats 2 → 0 → 1 → 3 → 2. This loop uses a program-dependent periodic tail. |
| [Stationary report](https://rule30.computer/#circuits?demo=growth&mode=duetwatch&t=16780) | The short program stays silent. [Flip one register cell](https://rule30.computer/#circuits?demo=growth&mode=duetwatch&flip=1&t=16721) to make it report. |

The [two-bit machine](WATCH_DUET.md) reuses a fixed amount of state.
A separate [growing register](QUAD_COMMAND_PAIR.md) recovers two old
inputs after resets and uses them in five gates. Other verified results
include [three writes to one comparison address](TWIN.md),
[simultaneous scanner readback](COMPASS_PARALLEL.md),
[arbitrary-width addition](RING_SCAN.md),
[permanent control of a detector’s timing](QUICK_LIFETIME.md),
[one-scratch Boolean compilation](TRANSIT_ACTIONS.md) and a
[bound on physically reachable actions](TRANSIT_ENTROPY.md).
The central open problem is how one finite program can repeatedly
retrieve and update an unbounded amount of data.

**[Two gates share one physical cell](https://rule30.computer/#circuits?demo=growth&mode=gatepair&t=11489).**
Choose any of the 16 instructions for G and any for F. The new
[compiler](SCANNER_CHAIN.md) handles all **256 pairs**. It chooses
an initial word and independent encodings of A, B and C from the
two gate names. The first answer X = G(A,B) is the actual bit that
the second gate uses to compute F(X,C).

Try two NANDs with all inputs one. The five commands are `11S1S`.
The S command reads the changing word.

| Tick | Site 296 | Ordinary | [Change just X](https://rule30.computer/#circuits?demo=growth&mode=gatepair&flip=1&t=11489) |
| ---: | --- | ---: | ---: |
| 953 | Write A | 1 | 1 |
| 3,587 | Write B | 1 | 1 |
| 6,221 | [Compute X](https://rule30.computer/#circuits?demo=growth&mode=gatepair&t=6221) | 0 | 0 → 1 |
| 8,855 | Write C | 1 | 1 |
| 11,489 | Compute NAND(X,C) | 1 | 0 |

Lean proves the [two-gate theorem](Rule30/CompassCompiler.lean),
including the effect of forcing X to either value. An independent
replay matched all 6,144 ordinary and comparison runs. A single
detector can ignore all earlier writes and report just a final one.
[Try all four commands](https://rule30.computer/#circuits?demo=growth&mode=write&t=8855)
or [build one gate](https://rule30.computer/#circuits?demo=growth&mode=writegate&t=6221).

**Universality remains open.** This compiler handles two dependent
gates. Keeping the controller running is possible, but its data word
changes. We have no general rule for passing the resulting word to
the next computation while preserving access to growing memory.

Other recent results include [eight cyclic instructions](QUAD_COMMAND.md),
[a stored answer recovered after reset](QUAD_COMMAND_RECALL.md),
[a loop where a bit changes gate timing](QUICK_TWENTY.md), and
[a repeating program with a moving reader](WATCH_RELAY_CYCLE.md).

**One scanner keeps coming back.** Every 2,634 ticks the same three
cells feed a gate. Its result sets a counter. A second gate restores
the count to one, then the scanner reads the changed word again.
On [input zero](https://rule30.computer/#circuits?demo=growth&mode=scanraw&t=3587)
the first two results are both one. [Flip only the first result](https://rule30.computer/#circuits?demo=growth&mode=scanraw&flip=1&t=3587).
The next operands change from `010` to `101` and the next result is zero.

**[Pick any twelve output bits](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927).**
The [accelerated search](SCANNER_SEARCH.md) found all 4,096 sequences by
varying just eighteen sites of the initial row. An independent simulation
replayed all 49,152 outputs. A [separate Lean run](SCANNER_SEARCH.md#what-lean-checks)
verified all 4,096 witnesses and the detector timing for all twelve passes.
The table supplies a starting word. The
simulator runs Rule 30 to compute every reading.

| Input | Readings | Detector |
| ---: | --- | --- |
| [1,859](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927) | `010101010101` | Alternates for twelve visits |
| [19,449](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000001&t=29927) | `000000000001` | First report at tick 29,927 |
| [68,012](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000000&t=31608) | `000000000000` | Silent through tick 31,607 |

Lean proves the [return and measurement law](COMPASS_SCANNER.md) for
**every** pass and the [last two detector results](Rule30/CompassExamples.lean)
for **every** tick in the displayed interval. Choosing twelve outputs
in advance is a finite capability. We still need an unbounded way to
select and reuse earlier results as the program runs.

**Rule 30 compares two unbounded lengths.** Set one flipped bit on
the left and one 31-cell patch on the right. A fixed nine-cell window
reports [less than](https://rule30.computer/#circuits?demo=growth&mode=junction&word=1%2F2&t=4141),
[equal](https://rule30.computer/#circuits?demo=growth&mode=junction&t=4141)
or [greater than](https://rule30.computer/#circuits?demo=growth&mode=junction&word=2%2F1&t=4141).
Step forward four ticks. Site 3 now holds the equality bit.

This gives a precise answer to the finite-state question.
The [Lean proof](JUNCTION.md) shows that no finite automaton reading
the input once from left to right can reproduce that bit for every
pair of lengths, even with a separator. The reader watching Rule 30
needs no deadline. It waits for the first of three local patterns.

**The answer can start another program.** When the left length is at
most the right, [a receiver](Rule30/JunctionControl.lean) loads the
answer into a counter. The two examples below use identical control
cells and the same commands, `00101`.

| Inputs | Site 3 at tick 4,145 | Counts starting at tick 4,983 |
| --- | --- | --- |
| [1 and 1](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&t=4983) | 1 | 1 → 2 → 3 → 0 → 0 → 1 |
| [1 and 2](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&word=1%2F2%2F00101&t=4983) | 0 | 0 → 0 → 0 → 1 → 2 → 0 |

[Flip only the equality bit](https://rule30.computer/#circuits?demo=growth&mode=eqcounter&flip=1&t=4983)
in a comparison copy. The first run now follows the second sequence.

**Four subtractions use the same digits.** A six-bit example shows
[3 → 2 → 1 → 0 → 63](https://rule30.computer/#circuits?demo=growth&mode=fourpass&t=1566).
The [general proof](FOUR.md) covers any finite width. Two low digits
determine which subtraction borrows from the higher digits. A fifth
subtraction can require a second such borrow.

| Experiment | What to watch |
| --- | --- |
| [A bit changes the delay](https://rule30.computer/#circuits?demo=growth&mode=rhythm&t=738) | Three live cells set a [45, 63 or 81 tick delay](WATCH_FIFTEEN.md). Flip the last decision to report at 808 instead of 819. |
| [AND sets the speed](https://rule30.computer/#circuits?demo=growth&mode=rate&t=360) | The receiver sees four blocks or zero. The resulting bit feeds a NAND. |
| [A count selects a digit](https://rule30.computer/#circuits?demo=growth&mode=stagger&t=300) | [One marker](WATCH_STAGGER.md) determines when to remove a block and which moving digit to use. |
| [Read after reset](https://rule30.computer/#circuits?demo=growth&mode=compass&t=2690) | [Two counts](COMPASS.md) reset to zero. A later XOR still distinguishes them. |
| [XOR starts a counter](https://rule30.computer/#circuits?demo=growth&mode=port&t=671) | In a [different layout](COMPASS_FEEDBACK.md) the XOR controls the next counter and its later writes. |
| [Subtract twice](https://rule30.computer/#circuits?demo=growth&mode=twopass&t=1272) | The [low digit](TWICE.md) sets the time of the borrow into all the others. |
| [Subtract one](https://rule30.computer/#circuits?demo=growth&mode=borrow&t=624) | `101000` becomes `100111`. Each [written digit](DIAMOND.md) controls the next borrow. |
| [Add one repeatedly](https://rule30.computer/#circuits?demo=growth&mode=quarter&t=180) | Two binary digits [carry](WATCH_QUARTER.md) every other step. Any of 16 instructions can combine them. |
| [Count twelve-cell blocks](https://rule30.computer/#circuits?demo=growth&mode=distance&t=330) | Twelve blocks give the first report at 360. [Compare two lengths](https://rule30.computer/#circuits?demo=growth&mode=far&t=330) to deliver a [gate into NAND](WATCH_FAR.md). |
| [Write before choosing](https://rule30.computer/#circuits?demo=growth&mode=addressed&t=1918) | A [moving address](TRAVELING_DISPATCH.md) chooses between a fresh write and the complement of its neighbor. |
| [Two marked gates](https://rule30.computer/#circuits?demo=growth&mode=marked&t=117) | The [first two hits](QUICK_ECHO.md) deliver any two gates in sequence. The clock keeps running. |
| [Far NAND](https://rule30.computer/#circuits?demo=growth&mode=outpost&t=274) | A [distant register](QUICK_REMOTE.md) can also [apply OR or NOT](https://rule30.computer/#circuits?demo=growth&mode=remotegate&t=275) or [bring a bit back](https://rule30.computer/#circuits?demo=growth&mode=returnline&t=248). |

**Universality remains open.** An unbounded comparison goes beyond a
finite scanner. To match a universal machine we still need to reuse
growing memory under the control of the computation itself for
arbitrarily many steps. The [proof plan](PROOF_PLAN.md) lists five
routes and distinguishes them from [finite register control](TRANSIT_PARITY.md).

<details>
<summary>Countdowns, distant gates and recurring reports</summary>

**A reset can leave a readable record.** Start the same four commands
from [12](https://rule30.computer/#circuits?demo=growth&mode=compass&t=2690)
or [13](https://rule30.computer/#circuits?demo=growth&mode=compass&word=13%2F1101&t=2690).
Both counters reset to zero, then reach one and two. At tick 2,690
three cells read `100` or `101`. Step once. The middle cell now gives
1 or 0, distinguishing the original counts. The [proof](COMPASS.md)
covers a family of arbitrarily delayed comparisons.

**Two input lengths can start the same program.** A countdown
feeds a three-state register through an [89-cell connector](COUNTED.md).
With XOR on 11, both routes compute zero.
The [short route](https://rule30.computer/#circuits?demo=growth&mode=counted&state=3&t=684)
turns it into state 0. The [long route](https://rule30.computer/#circuits?demo=growth&mode=counted&t=684)
turns it into state 2. Both reach site 1101 at tick 684. All program
and receiver cells are identical. Only the second run reports, first
at tick 2,865. A true XOR would give state 1 on both routes.

[Distant gates](QUICK_JUMP.md) cover all sixteen Boolean functions
and choose an 8- or 16-tick return. A [parity detector](QUAD_CARRY.md)
copies its previous result to two inputs of the next controller.
[Transfers to increasing sites](QUAD_RISING.md) prove an effect
between successively farther addresses in separate comparisons.

</details>

### A seven-cell counter

**A counter can grow, shrink and report at zero.** At site 1, count
complete copies of `0100110`. Every four ticks the cells that follow
these blocks decide whether to add up to three units or consume one.
Attempting to subtract from zero gives the first `01` at sites 0 and 1.
[Lean verifies the counter](WATCH_UNARY.md) for every finite input word.

| Try it in the simulator | What happens |
| --- | --- |
| [Start at 3](https://rule30.computer/#circuits?demo=growth&mode=unary&t=28) | Three increases and six decreases bring the count to zero at tick 268. The detector reports at 308. |
| [Start at 4](https://rule30.computer/#circuits?demo=growth&mode=unary&word=4&t=336) | One extra block changes the outcome. The proof guarantees silence forever. |
| [Program +1 or −1](https://rule30.computer/#circuits?demo=growth&mode=policy&t=125) | One gate chooses the sign. Another produces a repeating bit. All 256 pairs work for a single programmed update. |
| [Use the count in NAND](https://rule30.computer/#circuits?demo=growth&mode=handoff&t=205) | From one block, the new count is zero or two. On a missed test the accumulator receives that distinction and uses it in the next write. |
| [Flip one alarm bit](https://rule30.computer/#circuits?demo=growth&mode=counterflip&flip=1&t=157) | A separate copy reports at tick 205. The original stays silent with the same count. |

**Three more steps toward autonomous control** work in separate
constructions.

- [Two records return](https://rule30.computer/#circuits?demo=growth&mode=remote&t=3299)
  to site 1 for [XNOR](QUAD_REMOTE.md) after ten quiet reads. Change
  either stored bit at tick 544 on input 00 to reverse the result.
- [A NAND sets its own clock](https://rule30.computer/#circuits?demo=growth&mode=pace&t=21).
  The [next instruction](QUICK_DISPATCH.md) starts in 8 ticks after a
  one or 16 after a zero. This continues indefinitely.
- [A controlled flip](https://rule30.computer/#circuits?demo=growth&mode=dyadic&t=1292)
  hands its result to the [next gate](DYADIC_CHAIN.md) at the same
  cell and tick. This chain has no last stage. Its gate times grow
  by a factor of four, and the launch time chooses the operands.

### Two programmable gates

**One gate can feed any other gate.** Choose G and H from all 16
instructions. Two fixed patterns report R = G(A,B) and then H(A,R)
or H(B,R). [Lean checks all 512 programs](QUICK_COMPOSITION.md),
including a one-cell test of whether the second gate uses the value
that reached it. Neither detector ever reports again.

[Try the half adder](https://rule30.computer/#circuits?demo=growth&mode=compose&t=60)
with both inputs set to 1. Gate 6 computes the sum by XOR. Gate 2
computes carry by testing A AND NOT sum. Both answers travel from
site 4 to site 2 on the same orbit.

| Tick | What to watch |
| ---: | --- |
| [60](https://rule30.computer/#circuits?demo=growth&mode=compose&t=60) | The first 15-cell pattern announces sum 0. |
| [64](https://rule30.computer/#circuits?demo=growth&mode=compose&t=64) | The sum arrives at site 2, where the second gate takes its operand. |
| [140](https://rule30.computer/#circuits?demo=growth&mode=compose&t=140) | The second pattern announces carry 1. |
| [Flip the sum](https://rule30.computer/#circuits?demo=growth&mode=compose&flip=1&t=92) | In a separate copy, change just site 2 after tick 64. Carry is now 0 and arrives at 92. |

This two-gate program has a preset
[clock cutoff](QUICK_CUTOFF.md). In a separate
[two-register loop](https://rule30.computer/#circuits?demo=growth&mode=travelpair&t=3807)
the last two computed values feed a NAND gate indefinitely. That
[loop](TRAVELING_PAIR.md) uses only two bits of state. The central
challenge is to keep making data-dependent decisions with a growing
supply of writable memory and no preset deadline.

- [Two independent answers](https://rule30.computer/#circuits?demo=growth&mode=outputs&t=236)
  cover all [256 maps from two bits to two bits](QUICK_RETURN.md).
- [A traveling NOR chain](https://rule30.computer/#circuits?demo=growth&mode=frontnor&t=3893)
  starts from [NAND of two literal cells](TRAVELING_NOR.md).
- [A second decoder](WATCH_DUAL.md) takes two previously computed
  operands. [Two selectable banks](WATCH_BANKS.md) retain a choice
  across arbitrarily many visits.
- [A moving target](MINI_CONTACT.md) receives a new write after
  642 operations. [A selector](SWITCH_CHAIN.md) can change every
  subsequent address.
- [A stationary controller](QUAD_STATION.md) reads a site beyond its
  finite input. A [programmable detector](QUICK_PRIORITY.md) can
  report on any chosen round.
- [Nine-bit coverage](TRANSITIVITY.md) and a [criterion for arbitrary
  register widths](TRANSIT_WALK.md) concern externally chosen read
  times. They leave autonomous control open.

### Stored results after a clear


One Rule 30 run can clear a register, recover a computed answer
from storage and use it in another write. The [Lean proof](WATCH_LOAD.md) covers all 16 gates, arbitrary
finite right words and the remaining commands on the same orbit.

[Run XOR followed by NAND](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2394)
with `A = B = C = 1`. The only input is the initial row.

| Tick | What to watch |
| ---: | --- |
| [2,694](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2694) | The register is zero. All four input choices now agree everywhere through site 32. Site 71 holds XOR(A,B), one of 16 simultaneous answers. |
| [2,900](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2900) | After 206 ticks, the XOR answer is at site 2. Input C is at −5. |
| [3,000](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=3000) | The same register contains NAND(XOR(A,B), C) = 1. The detector first reports one tick later. |
| [Change B](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=5&t=3060) | With B = 0 the final bit is zero. Lean proves the detector stays silent forever. |

[Run two loads with an early exit](https://rule30.computer/#circuits?demo=growth&mode=tasks&t=6001).
A program can freely mix gate loads, NAND instructions, clears and tests.
The example reaches its second load. Changing the first input pair makes
it [exit after one load](https://rule30.computer/#circuits?demo=growth&mode=tasks&word=611%2F1%2F%3F%2F811%2F%3F&t=3001).
Each load still gets A and B from the prepared program. For universality
we need a way to let computed data decide which growing records to
use next, with no limit imposed by the initial program length.

<details>
<summary>More recent results and their interactive replays</summary>

| Construction | What works |
| --- | --- |
| [Two previous operands](WATCH_DUAL.md) | [Recover Q and R](https://rule30.computer/#circuits?demo=growth&mode=dualread&t=5700), [combine Q with a third bit](https://rule30.computer/#circuits?demo=growth&mode=third&t=5800) or [test each saved bit](https://rule30.computer/#circuits?demo=growth&mode=drive&t=5600). |
| [Two selectable banks](WATCH_BANKS.md) | [Hand the selector to NAND](https://rule30.computer/#circuits?demo=growth&mode=bankroute&t=6090), [test both stored values](https://rule30.computer/#circuits?demo=growth&mode=bankpoll&t=45) or [change the selected site](https://rule30.computer/#circuits?demo=growth&mode=bankflip&flip=1&t=45). |
| [A fresh input to AND](QUAD_STATION.md) | [Trace site 26 into the fixed detector](https://rule30.computer/#circuits?demo=growth&mode=quad&t=1088). The last occupied site was initially 21. |
| [NOR selection](RADIAL_MUX.md) | [Choose between two stored bits](https://rule30.computer/#circuits?demo=growth&mode=radial&t=346) and pass the answer to a new NOR. |
| [Timed read](QUICK_PRIORITY.md) | [Select a round](https://rule30.computer/#circuits?demo=growth&mode=timed&t=339) for a single report with no false alarms. |
| [Conditional switch](SWITCH_CHAIN.md) | [Change a second write](https://rule30.computer/#circuits?demo=growth&mode=switch&t=12) to redirect later addresses. |
| [Delayed reuse](MINI_CONTACT.md) | [Follow a result across 642 links](https://rule30.computer/#circuits?demo=growth&mode=contact&t=17968) to another write on the same moving path. |
| [Three recurring bits](DYADIC_CHAIN.md) | [Trace eight different states](https://rule30.computer/#circuits?demo=growth&mode=ripple&t=512) at 256-tick intervals. |
| [Nine-bit coverage](TRANSITIVITY.md) | [Choose any nine-bit word](https://rule30.computer/#circuits?demo=growth&mode=transit&t=1345). The same orbit shows all 512 words by tick 1,685. |
| [Reading after a clear](WATCH_STORE.md) | [Inspect 16 simultaneous gate answers](https://rule30.computer/#circuits?demo=growth&mode=recall&t=300). [Flip site 70](https://rule30.computer/#circuits?demo=growth&mode=recall&flip=1&t=700) in a separate run to turn an AND report into permanent silence. |
| [Command stream](WATCH_PROGRAM.md) | [Choose a gate by the number of passes](https://rule30.computer/#circuits?demo=growth&mode=select&t=100) or [mix NAND, clear and test](https://rule30.computer/#circuits?demo=growth&mode=storecmd&t=600). |
| [Short write cycle](MINI.md) | [Write a stored target every 28 ticks](https://rule30.computer/#circuits?demo=growth&mode=mini&t=140). Each actual result feeds the next gate. The same fixed tails supply new records forever. |
| [Stored targets](PACKET_TARGET.md) | [Choose a finite program](https://rule30.computer/#circuits?demo=growth&mode=target&t=332) or [repeat a record cycle](https://rule30.computer/#circuits?demo=growth&mode=supply&t=330). The [cyclic proof](PACKET_SUPPLY.md) allows the left period to depend on the cycle. |
| [Stationary clock](QUICK_CLOCK.md) | [Feed a gate to NAND](https://rule30.computer/#circuits?demo=growth&mode=gate8&t=64) or [run two NANDs](https://rule30.computer/#circuits?demo=growth&mode=chain8&t=31). The clock guarantees a [physical data transfer](QUICK_ACTIVITY.md) in [every 17 rounds](https://rule30.computer/#circuits?demo=growth&mode=quick&t=132). |
| [Two clock stations](QUICK_CHOICE.md) | [A gate selects which station will signal forever](https://rule30.computer/#circuits?demo=growth&mode=beacon&t=63). The other is silent even during startup. |
| [Decisions and arithmetic](SENSOR_SYNTH.md) | [Program eight branch decisions](https://rule30.computer/#circuits?demo=growth&mode=schedule&t=2617) or [compute a delayed half-adder and recover both inputs](https://rule30.computer/#circuits?demo=growth&mode=adder&t=23878). |
| [Four-state control](LIVE_FEEDBACK.md) | [Program any of 256 transitions](https://rule30.computer/#circuits?demo=growth&mode=live&t=155). The first selected read determines the second address. |
| [Two visits to one target](TWIN_NAND.md) | [Pass each write to the next NAND](https://rule30.computer/#circuits?demo=growth&mode=twin&t=1165). After the finite program the running bit keeps inverting. |
| [Traveling gate](TRAVELING_NAND.md) | [See a new destination every 390 ticks](https://rule30.computer/#circuits?demo=growth&mode=front&t=1990). All earlier ticks matched the background there and farther left. |

</details>

### A stop test on an indefinitely growing word

Every four ticks Rule 30 rewrites a hexadecimal word
and checks its first digit. The first `01` at two stationary cells
is the machine’s report. The word can keep growing forever.
The [Lean proof](WATCHED.md) covers every input and every live pass.
The rewrite rule is fixed. We still need an encoding of a universal
program and a proof that the detector reports exactly when it halts.

### One bit decides whether the machine stops

| Start | Follow the bit | Outcome |
| --- | --- | --- |
| [`88AA2`](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=0) | [Site 33 at tick 20](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=20) | [First report at tick 108](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=108) |
| [`882A2`](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=0) | [Site 13 at tick 56](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=56) | [Permanent silence proved at tick 72](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=72) |

The two initial rows differ only at site 13. At tick 20 they differ
only at site 33, twelve cells beyond the end of the initial input.
The difference returns to site 13. Both runs use ordinary Rule 30.
[Lean checks the entire rows](Rule30/WatchedSwitch.lean).

For a longer example, [follow `71A09`](https://rule30.computer/#circuits?demo=growth&mode=watch&t=240).
Two identical 15-byte runs precede the first report at tick 240.
Change [one fresh cell](https://rule30.computer/#circuits?demo=growth&mode=watch&flip=1&t=140)
at tick 28 in a separate comparison. The low bytes agree through tick
120, then diverge. The changed run stays silent forever.

### Memory and feedback

- [Watch a first write choose a target](https://rule30.computer/#circuits?demo=growth&mode=fresh&t=281).
  An expanding word reaches site −8 at tick 9. Restoring that bit to its
  background value reverses every later choice between two targets.
  [The proof](FRESH_STORAGE.md) also connects new cells to recurring
  writes at unboundedly many locations on this same orbit.
- [Read a changing input again](https://rule30.computer/#circuits?demo=growth&mode=sensor&t=5228).
  Every 373 ticks the [controller](SENSOR_ORBIT.md) reads seven current
  sites, branches and sends a gate output back. A stationary detector
  reports the positive samples. Try [Rescan](https://rule30.computer/#circuits?demo=growth&mode=sensor&state=0&t=379)
  to let the next read decide afresh.
- [Watch a word grow](https://rule30.computer/#circuits?demo=growth&mode=grow&t=41).
  Enter `1023`. After padding, the word has 7 digits. Every pass rewrites
  all digits and supplies 4 more. After 7 passes the entire physical row
  is a fresh encoding of the 35-digit result, shifted 7 sites right.
  [The proof](GROWING_WORD.md) works for every finite input and every pass.
- [Read beyond the end marker](https://rule30.computer/#circuits?demo=growth&mode=append&t=7958).
  A finite program ends. [New records](APPEND.md) keep arriving forever.
  At a checkpoint [every old low bit](REREAD.md) feeds its own later gates.
  What gets added is still restricted to alternating zeros and padding.
- [Follow a stored pair](https://rule30.computer/#circuits?demo=growth&mode=retain&t=512).
  Address and data `010` at tick 338 return intact at tick 512.
  Choose **Flip one cell**. The next read becomes `000` and the second
  bank changes its destination at tick 620. The [retention proof](RETAINED.md)
  also covers replacing any combination of the three cells in a diagnostic copy.
- [Compute a gate enable](https://rule30.computer/#circuits?demo=growth&mode=fuse&t=291).
  The [first operation](NAND_FUSE.md) determines whether the second one
  can toggle a stored target. The net target is `p XOR (q AND r)`.
  This holds for any finite array size. Feeding the answer to the active
  controller on a growing tape is still open.

**Reading the simulations.** Each animation computes Rule 30 from an initial
row. A diagnostic flip changes one site after the indicated sample.
The nearby visits in the browser let you inspect individual gates. The
proofs of simultaneous sweeps and archive checkpoints use much longer
waits. For example, the first archive interval exceeds 2<sup>36000</sup> ticks.

| Result | Try it in the simulator | Construction and proof |
| --- | --- | --- |
| Every gate can report true at tick 52 or stay silent forever. | [Try NAND](https://rule30.computer/#circuits?demo=growth&mode=watchgate&t=52) | [Gate proof](Rule30/WatchedGates.lean) |
| A NAND of four cells chooses a left or right path. Both supply a return bit. | [Choose a direction](https://rule30.computer/#circuits?demo=growth&mode=fork&t=44) | [Branches](FORK_LOOP.md) |
| Each NAND selects both operands of the next gate. A separate loop visits all four codes. | [Change the choices](https://rule30.computer/#circuits?demo=growth&mode=echo&t=150) | [Two writes](ECHO_ARCHIVE.md) and [pair program](ECHO_PATH.md) |
| One nonlinear gate sets both fresh cells while old triples compute in parallel. The new pairs alternate. | [Follow both copies](https://rule30.computer/#circuits?demo=growth&mode=couple&t=468) | [Growing array](COUPLED_READ.md) |
| A register selects a bit from the remaining program. Its answer moves the boundary by 224, 228 or 232 digits. | [Track the boundary](https://rule30.computer/#circuits?demo=growth&mode=boundary&t=314) | [Moving commands](PACKET_DIAGONAL.md) |
| A second sweep uses the entire first vector. A third restores the input. All three repeat. | [Inspect one slot](https://rule30.computer/#circuits?demo=growth&mode=sweeps&t=491) | [Three masks](NAND_SWEEPS.md) |
| An incoming NAND bit and an independent program bit steer two writes on each destination. | [Two selectors](https://rule30.computer/#circuits?demo=growth&mode=dual&t=475) | [Two-pass tape](DUAL_TAPE.md) |
| A selector changes which of two visits carries a late write. | [Early or late](https://rule30.computer/#circuits?demo=growth&mode=wave&t=65) | [Two controls](WAVE_TAPE.md) · [Copies at new addresses](WAVE_ARCHIVE.md) |
| A signal passes back through its starting site and reaches a stationary alarm. | [Watch the return](https://rule30.computer/#circuits?demo=growth&mode=trip&t=120) | [Round trip](ROUND_TRIP.md) · [Repeated trips](RETURN_LOOPS.md) |
| An adapter turns a comparison on a running source into a fixed alarm. The capture time is supplied. | [Find a pair](https://rule30.computer/#circuits?demo=growth&mode=capture&t=19266) | [Stationary capture](CAPTURE.md) |

<details>
<summary>Earlier milestones and worked examples</summary>

[Watch two banks interact](https://rule30.computer/#circuits?demo=storage&mode=banks&t=8192).
X0 became 1 at tick 4,096, so the second write goes to Y1. Click
**Flip one cell** to see what would have happened if X0 had been 0.
At tick 8,192 the same two Y cells hold `00` instead of `11`.

| Result | Try it in the simulator | Construction and proof |
| --- | --- | --- |
| The last X write selects the next Y write. A readout then uses just that Y cell. | [Trace four rounds](https://rule30.computer/#circuits?demo=storage&mode=banks&t=8192) | [Two banks](TWO_BANKS.md) |
| Each output controls a change to the next independently loaded pair, for a tape of any finite length. | [Follow five pairs](https://rule30.computer/#circuits?demo=storage&mode=tape&t=56) | [Routed tape](ROUTED_TAPE.md) · [Simultaneous storage](BANK_SNAPSHOTS.md) |
| Two vectors have `k` joint ones. A fixed station receives `data[k]` from an independent array. | [Count to an address](https://rule30.computer/#circuits?demo=storage&mode=dot&t=53146) | [Timing and lookup](COLLISION_DOT.md) |
| Any three-state automaton can drive an eight-cell detector. Acceptance causes a signal every 17 ticks forever. Rejection leaves it silent at every tick. | [Watch the alarm](https://rule30.computer/#circuits?demo=storage&mode=alarm&t=885) | [Stationary detector](TRIT_LATCH.md) |
| A signal travels for 1,293 ticks to a second register. More signals follow every 52 ticks. The receiver combines each bit with its old value. | [Receive an XOR](https://rule30.computer/#circuits?demo=storage&mode=flow&t=4482) | [Recurrent write](RECURRENT.md) |
| One command changes in a diagnostic copy. It returns on the next pass with every other command intact. | [Compare the two runs](https://rule30.computer/#circuits?demo=storage&mode=store&word=11111%2F2&flip=1&t=8198) | [NAND store](NAND_STORE.md) · [Lean](Rule30/NandRewrite.lean) |
| A compiler places constants and copies of the inputs in one row. One cell reports the formula's value at a predetermined tick. | [Step through the five-state switch](https://rule30.computer/#circuits?demo=programs&mode=five&word=B&t=1028) | [Formula compiler](FIVE_PULSE.md) · [Lean](Rule30/FiveFormula.lean) |
| One changed cell on a repeating background starts an unbounded counter. Each digit controls a carry and is revisited infinitely often. | [Follow the first eight launches](https://rule30.computer/#circuits?demo=programs&mode=digits&word=8&t=3072) | [Counter](RULER.md) · [Lean](Rule30/RulerCarry.lean) |
| A 43-bit program returns intact every 2,048 ticks. The second gate can read a value the first gate wrote a round earlier. | [Run two linked gates](https://rule30.computer/#circuits?demo=programs&mode=paired&word=88&state=24&t=4096) | [512 programs](PROGRAMMABLE.md) · [Lean](Rule30/Programmable.lean) |
| A computed bit chooses between three and four writes. The next stage reads the result and makes the next choice, indefinitely. | [Trace four decisions](https://rule30.computer/#circuits?demo=programs&mode=chain&word=01&t=157) | [Selector chain](CHAIN.md) · [Lean](Rule30/Crossing/Infinite.lean) |
| A repeating program uses its last result to choose a polynomial zero test. Its operands are fixed at initialization. | [Loop a branch program](https://rule30.computer/#circuits?demo=programs&mode=branch&word=XH&t=12360) | [Branching](BRANCHES.md) · [Lean](Rule30/BranchLoop.lean) |
| A scheduled read of site zero tests any integer polynomial on sign words. | [Check a product](https://rule30.computer/#circuits?demo=programs&mode=product&word=%2B--&t=294564) | [Arithmetic](POLYNOMIALS.md) · [Lean](Rule30/Polynomial.lean) |

**What happens when a command changes?** The [NAND store](NAND_STORE.md)
needs at most `6m + 1` initial cells for `m` commands. Flip one command at
its time of use in a diagnostic copy. On the next pass the machine reads
the changed command, preserves every other command and recomputes the
affected results. Run `python3 nand_store.py 11111 --write 2 0 --replay`
to see both passes.

A second [formula compiler](SEVEN.md) gives an elementary upper bound on
runtime. [Its answer reappears](https://rule30.computer/#circuits?demo=storage&mode=seven&word=11&t=6720) every 112 ticks, moving 49 sites left each
time. A [signed register](PHASE_MEMORY.md) represents every integer. It
advances by one every 384 ticks and can [cross zero](https://rule30.computer/#circuits?demo=storage&mode=signed&word=-3&t=1152).

</details>

The [proof plan](PROOF_PLAN.md) follows the periodic-background standard
used for Rule 110. Put a finite input between
fixed periodic backgrounds and let a single orbit run for as long as
the computation takes. The missing step is a controller that can
repeatedly choose what to do with growing memory. A fixed detector also has to report exactly
when this running computation reaches its marked event.

<details>
<summary>More circuits to try</summary>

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
| [Addressing](SELECTIVE.md) | [16 gates choose an address](https://rule30.computer/#circuits?demo=storage&mode=address&t=16384) · [Register handoff](https://rule30.computer/#circuits?demo=storage&mode=send&t=31) |
| [NOR circuits](NOR_HANDOFF.md) | [Read a write twice](https://rule30.computer/#circuits?demo=storage&mode=nor&t=4038) · [Select a command](https://rule30.computer/#circuits?demo=storage&mode=choice&t=2152) · [Redirect the next pair](https://rule30.computer/#circuits?demo=storage&mode=relay&t=819) |
| [Array lookup](COLLISION_MEMORY.md) | [Find a shared bit](https://rule30.computer/#circuits?demo=storage&mode=collision&t=996) · [Select data at the first match](https://rule30.computer/#circuits?demo=storage&mode=match&t=2590) |
| [Arithmetic](COUPLED.md) | [4,096 two-register instructions](https://rule30.computer/#circuits?demo=storage&mode=coupled&t=3072) · [Eight-cell sequencer](https://rule30.computer/#circuits?demo=storage&mode=sequence&t=6) |
| [Growing registers](TAPPED.md) | [A zero branch at every depth](https://rule30.computer/#circuits?demo=storage&mode=scale&t=384) · [Three simultaneous copies](https://rule30.computer/#circuits?demo=storage&mode=archive&t=68) |
| [Control of stored pairs](REWRITTEN_TAPE.md) | [Write twice](https://rule30.computer/#circuits?demo=growth&mode=twice&t=43) · [Route a NAND](https://rule30.computer/#circuits?demo=growth&mode=dispatch&t=160) · [Overlap three banks](https://rule30.computer/#circuits?demo=growth&mode=rotor&t=8190) |
| [Growing edges](GROWING_WORD.md) | [Choose a block with any gate](https://rule30.computer/#circuits?demo=growth&mode=edge&t=22) · [Turn a signal at one switch](https://rule30.computer/#circuits?demo=growth&mode=marker&flip=1&t=13500) |
| [Stationary readouts](POLYNOMIAL_LATCH.md) | [Read a computed address](https://rule30.computer/#circuits?demo=growth&mode=tables&t=5604) · [Compare two signs](https://rule30.computer/#circuits?demo=growth&mode=balance&t=18873) |
| [Programs](https://rule30.computer/#circuits?demo=programs) | [Edit a four-input truth table](https://rule30.computer/#circuits?demo=programs&mode=lookup&word=6996&state=7&t=551890) · [Trace a returned write](https://rule30.computer/#circuits?demo=programs&mode=forward&flip=1&t=624) |

A flip is a diagnostic intervention. Compare it with the unedited run to see
whether a later read depends on the changed cell.

</details>

## How the computer works

1. **Encode the data.** Eight cells hold two bits in the pattern `10A1AA0B`.
   The register moves one site left per tick.
2. **Write the program.** Each hex digit selects a two-input Boolean function.
   The compiler turns the program into a finite patch on a repeating left
   background. Each arriving pair of cells supplies one control pulse.
3. **Read a result.** After one to eight pulses the register is valid again.
   B holds the gate result. The instruction also clears, preserves or flips A.
   The next instruction uses both updated bits.

The [featured program](REGISTER.md#run-a-56-instruction-program) uses **all
16 opcodes** to spell `RULE 30` in 56 instructions and 316 ticks. The browser
groups eight samples of B into each character. It keeps a transcript for the
viewer. The register retains only A and B. Try changing either initial bit.
The first byte changes, then instruction eight clears the register.

Lean verifies the [entire physical output](Rule30/Print.lean) and the
[exact power of the instruction set](Rule30/RegisterPower.lean). Arbitrarily
long programs induce just 28 different maps on the four possible final
register states. Repeated XOR counts modulo four. With one fixed instruction
block per letter and a test only on the final pair, even recognizing unary
lengths divisible by three is impossible. This bound is specific to the register.

**Can Rule 30 run a state machine?** A separate [packet computer](PACKETS.md)
runs **any three-state deterministic finite automaton**. Two swaps and a
merge implement all 27 transformations of a three-state register, each
in at most five packets. For example, the two swaps alone let you
[compute the remainder of a binary number modulo three](PACKETS.md#try-a-divisibility-test).
A moving reader consumes the program in the initial row. It cannot edit
the unread packets.

**Can it remember more than a fixed number of states?** A
[signed counter](WEIGHTED.md) stores an integer in a reader’s
position. Give it a word of pluses and minuses. A three-pass encoding
tests equality of their counts with two scheduled cell reads. A
quadratic-size encoding uses just **site 14** at a tick determined by
input length. Lean proves both tests.

**Can a later instruction use a zero test?** Yes. A [scheduled zero test](ZERO.md)
converts a delay into a fresh trit. With one fixed pair of follow-on
packets, the zero case takes 432 ticks and the positive case takes 444.
The test uses up the count. The input length determines when to sample.
A separate layout emits one trit per unit of delay and finishes with zero.

**Can it branch repeatedly?** A [loop of conditional tests](BRANCHES.md)
uses the last result to choose which of two polynomials to test. Any fixed
nonempty list can repeat indefinitely, with a periodic left tail and a
blank right tail. The controller carries one bit. The operands in the
repeating program are fixed.

**How much arithmetic can the machine do?** A [polynomial compiler](POLYNOMIALS.md)
supports signed integers, addition, negation and multiplication at arbitrary
depth. A physical cell at the origin tests whether the result is zero.
With an externally supplied witness, a fixed polynomial can verify membership
in any given computably enumerable set. The open step is performing the
unbounded search within a single orbit.

**Can a count be added to another number?** A [register of any chosen
precision](ACCUMULATOR.md) advances at each poll. At the first scheduled
zero, its phase is the initial value plus the signed count, modulo the
register size. The observer decodes the bits at this last poll.

**Does the timing information ever reach a physical gate?** Yes. A
[four-cell clock](WEIGHTED.md#can-a-rule-30-gate-itself-use-the-timing-difference)
tracks count parity. The final collision computes its NAND with a trit
predicate. A separate [rolling register](WAKE.md) shows all 16 binary
gates at once and feeds two results into later gates. An external
decoder can recover every earlier set of outputs from the final row.

**Can the program use a clock again?** Yes. A [40-cell clock](CLOCKS.md)
supports seven timing instructions. In a repeating program, a single
bit selects a delay of 1,524 or 1,548 ticks. A [four-phase clock](CLOCKS.md#test-a-residue-then-write-it-back)
can test a count modulo four and write the answer back. Lean proves that
changing a single site can change every later read of the repeating bit.

**Can a bit come back and affect a later write?** Yes. A separate
[one-bit loop](LOOP.md) loads one of two data bits, writes it inverted,
rereads it at the original site and moves one cell left every three ticks.
Lean proves it repeats forever, even with an arbitrary right continuation.
Its automatic operation after the load is inversion.

In the
[feedback experiment](FEEDBACK.md), two- and three-bit queues do this for
three rotations on one Rule 30 orbit, with every bit read at a fixed cell.
A four-bit version uses the XOR of two cells per bit. Lean checks all
starting states and the effects of flipping a write or a later read in
diagnostic copies. The templates were fitted to a finite horizon. Each fails
on the very next update for the all-zero input. The [research plan](PROOF_PLAN.md)
explains the missing step of keeping the queue working indefinitely.

**What would a longer queue buy us?** Even a perfect implementation of
this particular NAND update would cycle in at most $2n+1$ steps once it
settles, for $n$ queue bits. [Four proved limits](BOUNDS.md) explain why
we also study new update rules, moving readers and less restrictive ways
to encode a tape.

## What can run repeatedly?

| Initial row | What Rule 30 does | Limitation |
| --- | --- | --- |
| [One changed cell on a period-20 background](RULER.md) | Visits infinitely many counter digits, each infinitely often. A block carrying each digit controls the next one. | Carries follow a fixed schedule. |
| [Five register bits and 43 program cells](PROGRAMMABLE.md) | Repeats any three-input gate or two linked two-input gates every 2,048 ticks. The second gate can read a value the first gate wrote in the previous round. | The two writable bits return after at most four rounds. |
| [Two input cells and an unchanging program](CHAIN.md) | A selector controls whether three or four writes occur before a read. The result feeds the next selector forever. | One bit crosses each stage. |
| [Conditional tests](BRANCHES.md) | A bit selects between two polynomials. A zero test writes the bit for the next instruction, indefinitely. | The same operands return each round. |
| [Countdown with four raw data sites](CONTROL.md) | A Toffoli acts on each positive step or once at the exit. A separate chain lets a computed bit adjust a later operand. | The operand is used up or reloaded unchanged. |

## Constructions and research results

**[A gate that reads back two writes](RULER_RETURN.md).** Pick any digit
on the unbounded clock. After any even number of visits, one stored bit
controls whether the other changes the next gate. In an independent
[bank construction](BANK.md), a pair is written five ticks into a visit.
At tick 32 it changes the result and the timing of the next visit. A
fixed orbit has arbitrarily many banks active at once. Their separation
grows extremely quickly.

**[8,192 actions on four cells](ACTIONS.md).** One fixed 26-bit program
visits every map that freely supplied boundary signals can induce on a
four-cell strip. All 16 inputs use the same schedule. The observer chooses
which ticks to sample. An independent replay checks 1,048,576 input and
time combinations.

**[A compiler for any finite Boolean formula](FIVE_PULSE.md).** Give the
compiler a formula. It fixes where to put ordinary copies of the inputs
among constant cells. A stream of three physical instructions acts on
five states. A single cell reports the answer at a time determined by the
formula alone. The delay bound grows as a tower of exponentials. The
proof handles formulas too large for direct replay.

**[A return path into every gate](FORWARD.md).** Each command copies a
bit, writes its complement to the right, then reads it back. A different
bit on any leg changes the operand delivered to the remaining program.
Two independent fields select the next value. A [parallel array](CLOCK_TILES.md)
also produces every binary gate in each tile every 17 ticks. A separate
link carries one NAND into a second after an arbitrary number of delays.

```sh
python3 ruler.py 8
python3 selector_chain.py 01 --diagnostics
python3 programmable.py 88 11000
python3 forward_gate.py 111011 --initial 1 --flip 1 write
```

**[A programmable two-bit register](REGISTER.md).** Rule 30 can
execute any finite sequence of the 16 two-input Boolean functions.
Lean verifies the whole register after every instruction, successive
NAND gates on an arbitrary finite input and a persistent final answer.
The input supplies a finite program. Data-dependent generation of
further instructions remains open.

```sh
python3 register.py --gates 76e8a 11
python3 register.py --nand 11010011
```

**[Four packet machines](PACKETS.md).** One folds NAND, another applies
any one-bit operation, a third counts modulo three, and a fourth has
complete three-state control. The [proof](Rule30/PacketPrograms.lean)
covers every prefix of every input on one orbit. Reproduce the packet
search with the AVX-512, AVX2 or scalar runner.

```sh
make wire_machine_fast
python3 wire_machine_search.py all
python3 relay.py trit swap01 swap12 swap12 swap01 swap12
```

**[Moving registers](MOVING.md).** A five-cell register supports two
different instructions, giving eight reversible transformations. Two
other encodings load three independent bits. One shows the sum and carry
of a half-adder. The other applies a Toffoli gate every four ticks,
flipping the target if both controls are 1. The controls stay fixed.

**[A reversible three-bit router](ROUTING_LOAD.md).** A Toffoli gate
with two negative controls loads three independent input cells. Two
commands then generate exactly 192 permutations of the three-bit value.

**[Gates with many inputs](PULSES.md).** Any finite number of physical
switches can control a toggle. A series of these stages passes the
result of each operation to the next. The general timing bounds are large.

**[All four-input Boolean functions](LOOKUP.md).** On a common 16-cell
layout, an observer can select any of 65,536 functions by choosing a
site and a time. Each answer returns every 16 ticks along a moving line.
Run `make lookup_fast` and `./lookup_fast replay auto` to replay the
first 551,896 ticks on all 16 inputs.

**[A computed branch](ADDRESSING.md).** Two input cells control the
timing of a later read. The result also reaches a common sample point.
[A wider array](CROSSING.md) and [a growing scan](SWEEP.md) show how a
moving reader can encounter information written by an earlier one.

**[A growing clock and a transducer](ARITHMETIC.md).** An initial gate
selects the phase of an unbounded sequence of clock doublings. A separate
two-cell representation turns a physical observation into a question
about repeated passes of a three-state transducer.

**[Two copies from a finite seed](COUNTER.md).** A single 1 on a blank
background generates clocks with unbounded periods at its left edge.
They form a counter of any requested precision. Lean verifies a finite
encoder that sends the same input in both directions, with independent
readers at every tick. The spacing grows very quickly. Run `make clock_fast`
and `python3 fanout.py 0110 --ticks 215` for a four-bit demonstration.

**[An exact data channel](#a-moving-tape).** Rule 30 transports arbitrary
binary messages without distortion on a fixed, nonalternating periodic
background. Three nine-cell patterns read 0, 1 or blank every 48 ticks.
Lean verifies the full unread tape and silence between samples for every
input and every time. The channel is a shift. A universal construction
would also need a way to process and rewrite the arriving data.

**[A persistent NAND output](PROOF_PLAN.md#left-moving-signals-and-a-nand-gate).**
On a different period-28 background, two single-cell inputs give AND
at tick 4 and NAND at tick 7. Lean proves the NAND output remains
readable every four ticks as it moves left. The register uses this carrier for output.

**[Read the proof plan](PROOF_PLAN.md).** Lean verifies the reduction to
whole-tape passes and a bound that rules out the current alternating left
background for fixed-window universality. The main open step is an
autonomous Rule 30 implementation of the pass. Lean rules out the proposed
two-bit lookup table at both pilot clocks.

**[General alarm restriction](PROOF_PLAN.md#which-alarms-could-work).**
For every finite patch between periodic tails, Lean proves a linear
bound on the number of ticks needed to decide whether a stationary
`0`, `1` or `11` will ever occur. These three markers cannot report
universal halting under a computable encoding.

**[Five-cell alarm exclusion](Rule30/Plan/Header.lean).** Lean proves that
the pilot cannot be implemented on every input by a five-cell header,
distinct fixed blocks of width 1–6 and a left period of length at most
four if the halt detector lies inside the header. The result allows
any right period, any input-dependent trailer and any pass clock.

## A moving tape

```sh
python3 wire.py 01011010
make wire_fast
python3 wire.py --search --threads 4
```

The demo reports the eight bits on ticks 0 through 336, then blank at
tick 384. The search rediscovers two words that can be concatenated in
any order. Let `A = 00001000111000` and `B = 00001000111000111111`.

| Symbol | 48-cell word | Pattern at sites 26–34 |
| --- | --- | --- |
| 0 | AAB | `000000100` |
| 1 | ABA | `001111110` |
| Blank | BAA | `001110000` |

The input is stored right to left, with the first symbol starting at
site zero. Both ends repeat the blank word in physical order. Every
twelve ticks each tile returns exactly twelve sites farther right.
This implies unbounded transport across every join. At tick `48*n`,
the bit `k` slots to the left of the reader is input bit `n+k`, or a
blank after the end. See [the verification](PROOF_PLAN.md#transport-before-rewriting).

## Quick start

The reference simulator needs only Python 3.10 or later.

```sh
python3 rule30.py 0101 --ones 2 --steps 8
python3 rule30.py 000
```

The first command reads a tape that grows indefinitely. The second detects
the empty tape at tick 12. The printed tape is computed by the independent
tag interpreter. The Rule 30 simulation supplies the observed bit or halt.

Build the search runner with GNU Make and GCC with OpenMP. It selects
AVX-512, AVX2 or a 64-bit scalar kernel at runtime.

```sh
make fast pass_fast
python3 pass_search.py
./fast --rules '11,' --width 6 --period 6 --detector 4 --stride 10 --bound 2 --steps 2 --threads 4
```

To check the proofs, install [Lean via elan](https://lean-lang.org/install/).
The project pins Lean 4.19.0 and uses only its standard library. Z3 is
needed for the SMT search and the comparison tests.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make check
```

`make proofs` builds the Lean library and prints the axioms of the main
theorems. A clean build recomputes all 132 cases of the header theorem
in the Lean kernel. Allow about a minute and several GB of memory for
this step. `make test` runs the Python and native tests. `make check` also
compares the Lean and Python latch and wire encoders for all words of
length at most five, the two-way encoders and decoders through length
three, 37 command and register encodings and 36 detector cases
against independent light cones.
No solver result is assumed by a Lean proof.

## What is proved

Rows are functions from the integers to bits. The local update is
`left XOR (center OR right)`. Every result below concerns the infinite line.

| Lean module | Theorems and scope |
| --- | --- |
| [Front](Rule30/Front.lean) | A rightmost difference moves right one site per tick. A localized glider recurring against the same shifted background has that speed. Exact injective block simulation of an erasing automaton is impossible. |
| [Locality](Rule30/Locality.lean) | The light cone gives a linear delay lower bound when a head change must modify a distant end marker in a literal queue. Fixed-time updates with fixed displacement fail under these assumptions. |
| [Cascade](Rule30/Cascade.lean) | In coordinates `y(j,t) = x(offset+t-j,t)`, each cell toggles when either predecessor is high. For a periodic right tail of period q, any event on the first n cells in this frame occurs, if ever, before tick 2^(q+n). A blank right tail improves the bound to 2^n. A stationary observer falls outside this argument. |
| [Simulation](Rule30/Simulation.lean) | A cyclic tag system pops its head, appends the current rule on a 1, then advances the phase. Empty tapes halt. A simulation relation with initialization, positive durations, no early alarms and eventual halt signaling implies both directions of halting equivalence. |
| [Pinned](Rule30/Plan/Pinned.lean) | A site permanently equal to 1 fixes its next two neighbors within nine ticks. Any fixed detector on an alternating left background has a computable search bound. |
| [ShortAlarm](Rule30/Plan/ShortAlarm.lean) and [Probe](Rule30/Plan/Probe.lean) | A verified executable test for eventual `0`, `1` or `11` on any finite patch between periodic tails. |
| [Recurrence](Rule30/Plan/Recurrence.lean) | On any infinite row, `11` returns arbitrarily late at every fixed pair of sites iff the left side has no alternating tail and the orbit never becomes globally zero. This includes every nonempty finite seed on a blank background. |
| [Quiet](Rule30/Plan/Quiet.lean) | All eight detector tests are silent forever. Coverage of every pattern excludes every instantaneous predicate of that window. With alternating left tails, common-prefix encodings can give identical infinite traces on opposite pilot outcomes. |
| [Header](Rule30/Plan/Header.lean) | No fixed predicate of the five header cells detects the pilot's mark for this family of encoders. [The finite proof](Rule30/Plan/PackedCheck.lean) uses kernel reduction. |
| [Pass](Rule30/Plan/Pass.lean) and [Windows](Rule30/Plan/Windows.lean) | A complete scan with padding preserves marked-instruction reachability. Local window closure, initialization and decoding suffice for the proposed simulation. The concrete invariant is open. |
| [TwoBitPilot](Rule30/Plan/TwoBitPilot.lean) | Six inputs rule out any individual two-bit block lookup table for the pilot under either proposed clock, even with arbitrary fixed shared exteriors. |
| [Boundary](Rule30/Plan/Boundary.lean) | Two finite temporal traces suffice to replace any right exterior on the required output window. Lean verifies how to generate every trace class and force a new left bit. |
| [Growth](Rule30/Plan/Growth.lean) | A three-instruction source program doubles its logical tape each pass while preserving all input information. A Rule 30 implementation remains open. |
| [Wire](Rule30/Wire.lean), [WireTiles](Rule30/WireTiles.lean) and [WireEncoding](Rule30/WireEncoding.lean) | A ternary shift, exact continuous detectors, message initialization, preservation of the entire tape, and a time bound for every fixed detector on this channel. |
| [Two memory banks](Rule30/TwoBanksRead.lean) and [computed addresses](Rule30/AddressRead.lean) | Exactly one cell per bank changes. A later read depends on the selected cell. Changing the last X write redirects the next Y write. |
| [Routed pairs](Rule30/Crossing/BankPass.lean) and [long links](Rule30/Crossing/BankCarry.lean) | Any finite sequence of independent preloads on common periodic tails. A single changed output can affect all subsequent pairs. |
| [Delayed write](Rule30/RecurrentFlow.lean) and [NOR routing](Rule30/NorDestination.lean) | Recurring transfer between registers and selection of a destination by a computed gate on a separate single-cell seed. |
| [Computed index](Rule30/CollisionDot.lean) and [first match](Rule30/CollisionMemory.lean) | An input-dependent address routes the selected bit to a stationary gate. |
| [Stationary alarm](Rule30/TritProgram.lean) | Exact set of alarm times for every three-state binary automaton, including silence throughout a rejected run. |
| [Two-register programs](Rule30/Coupled.lean) and [sequencer](Rule30/Sequencer.lean) | Conditional arithmetic, a physical carry and a separate eight-cell program visiting every four-bit state. |
| [Deep registers](Rule30/TappedCPU.lean) and [copies](Rule30/ArchiveMemory.lean) | A conditional operation at every depth of the counter. On another orbit, arbitrarily many copies simultaneously retain a finite word. |
| [NAND commands](Rule30/NandRewrite.lean) and [loading](Rule30/NandLoad.lean) | Readback after any finite sequence of diagnostic rewrites, with arbitrary waits between passes. |
| [Two writes](Rule30/RulerReturn.lean) and [arithmetic control](Rule30/ArithmeticRuler.lean) | A physical gate at every digit and a recurring control supplied by a polynomial zero test. |
| [Signed memory](Rule30/PhaseMemory.lean) and [continuation](Rule30/PhaseBranch.lean) | Exact integer increments and a common arrival time for a gate testing nonnegative sums. |
| [Parallel banks](Rule30/Crossing/Parallel.lean) | Independent pairs on a finite array and repeated reads after a simultaneous diagnostic change. |
| [Seven-state compiler](Rule30/SevenFormula.lean) | Formula-dependent initialization using constants, input bits and their complements. Answers recur indefinitely. |
| [Action schedule](Rule30/ActionTiming.lean) | A raw four-cell strip realizes all 8,192 allowed maps within 65,536 ticks. |
| [Clock](Rule30/Clock.lean) and [Counter](Rule30/Counter.lean) | A finite search for a permanent flip at each power-of-two delay and a counter showing every n-bit word exactly once per cycle. |
| [Fanout](Rule30/Fanout.lean) and [RightDecode](Rule30/RightDecode.lean) | Finite seeds with append-compatible prefixes, two independently decodable copies at every time, and periodic simultaneous restoration. |
| [Commands](Rule30/Commands.lean) | A compiler for any finite sequence of pairs of control bits, with one-bit folds and a fixed periodic exterior. |
| [Register](Rule30/Register.lean) and [Nand](Rule30/Nand.lean) | All 16 Boolean gates, composable register instructions, arbitrary finite NAND folds and final carrier readout. |
| [Print](Rule30/Print.lean) and [RegisterPower](Rule30/RegisterPower.lean) | The 56-bit physical transcript, 28 distinct final-state effects, counting modulo four and the unary modulo-three exclusion. |
| [Loop](Rule30/Loop.lean) | A conditional load, indefinitely repeated one-bit feedback, and the effect of overwriting its physical write or read. |
| [MovingCounter](Rule30/MovingCounter.lean) | Eight reversible two-bit effects, a visible half-adder and a repeated encoded Toffoli with three independent inputs. |
| [Packet](Rule30/Packet.lean), [tables](Rule30/PacketTables.lean) and [programs](Rule30/PacketPrograms.lean) | Every three-state automaton, a tight five-command compiler and a perpetual counter modulo three. |
| [Weighted](Rule30/Weighted.lean) and [Displacement](Rule30/Displacement.lean) | State-dependent duration, signed accumulation and a decoder recovering both the count and the register. |
| [Balance](Rule30/Balance.lean) and [Square](Rule30/Square.lean) | Equal counts with two probes or one fixed site, at scheduled ticks. |
| [OtherAlarm](Rule30/Plan/OtherAlarm.lean), [BlockAction](Rule30/BlockAction.lean) and [QueuePeriod](Rule30/QueuePeriod.lean) | Sliding pair alarms, constraints on exact parallel block updates and the exact periods of ideal NAND queues. |
| [Routing](Rule30/Routing.lean), [power](Rule30/RoutingPower.lean) and [load](Rule30/RoutingLoad.lean) | Three raw inputs, every program prefix and the exact set of 192 permutations. |
| [Pulses](Rule30/Pulse.lean), [register](Rule30/PulseRegister.lean) and [chain](Rule30/PulseChain.lean) | Arbitrary-width toggle gates, readout by the instruction set and composition along a finite chain. |
| [Lookup](Rule30/Lookup.lean) | All 65,536 truth tables with recurring physical output. |
| [Crossing](Rule30/Crossing) | Conditional updates, delayed reads, a computed selector and a growing scan. |
| [Diagonal](Rule30/Diagonal.lean) and [Sections](Rule30/Sections.lean) | A transducer encoding and separation of distinct histories on a common suffix. |
| [Zero return](Rule30/ZeroReturn.lean) and [growing gate](Rule30/GrowingGate.lean) | A permutation on circular words, a doubling rule and a concrete growing clock. |
| [Ruler](Rule30/Ruler.lean), [carries](Rule30/RulerCarry.lean), [program](Rule30/RulerProgram.lean) and [exit](Rule30/RulerExit.lean) | A single defect supplies infinitely many recurring digits with causal carries. A programmed variant repeats a finite packet program. |
| [Programmable](Rule30/Programmable.lean) | A 48-cell layout with 512 programs, a proof of restoration and a sharp four-round bound. |
| [Formula compiler](Rule30/FiveFormula.lean), [physical steps](Rule30/FivePulse.lean) and [composition](Rule30/FiveRun.lean) | Each seed site is a constant or a literal input copy. A raw cell reports the value of any finite Boolean formula. |
| [Forward](Rule30/Forward.lean), [parallel array](Rule30/ClockTiles.lean) and [NAND link](Rule30/NandLink.lean) | Multiplexing with a two-tick return, parallel gates and an adjustable delay. |
| [Selectors](Rule30/Crossing/Infinite.lean) and [periodicity](Rule30/Crossing/Tail.lean) | An indefinitely reusable read with data-dependent timing. |
| [Toffoli countdown](Rule30/ToffoliCountdown.lean) and [counter program](Rule30/CounterProgram.lean) | Register updates during a countdown and a control bit that adds to or subtracts from another operand. |
| [Branch](Rule30/Branch.lean), [handoff](Rule30/BranchRail.lean), [finite driver](Rule30/FiniteDriver.lean) and [loop](Rule30/BranchLoop.lean) | A sequence of conditional tests with both a finite continuation and a repeating version on periodic tails. |
| [Polynomial](Rule30/Polynomial.lean) and [Diophantine](Rule30/Diophantine.lean) | A polynomial compiler, a single-site zero test, and an explicit reduction conditional on a Diophantine representation. |
| [Arithmetic](Rule30/Arithmetic.lean), [Odometer](Rule30/Odometer.lean) and [Accumulator](Rule30/Accumulator.lean) | Adding a countdown to an arbitrary-precision register and a limit on fixed-width serial arithmetic. |
| [Countdown](Rule30/Countdown.lean), [Preload](Rule30/Preload.lean) and [ZeroTest](Rule30/ZeroTest.lean) | A destructive zero test, an arbitrary continuation on the same orbit and a unary countdown. |
| [PhaseGate](Rule30/PhaseGate.lean) | A clock marker and a terminal physical NAND of count parity and a trit predicate. |
| [Channel](Rule30/Channel.lean) and [PeriodicChannel](Rule30/PeriodicChannel.lean) | Composition with changing register widths, including indefinite execution on a periodic stream. |
| [PhaseLatch](Rule30/PhaseLatch.lean) and [ClockLoop](Rule30/ClockLoop.lean) | Parity-dependent delay, trit transfer, self-timed repeating control and single-site interventions. |
| [ClockFour](Rule30/ClockFour.lean) | Physical equality modulo four, conditional write and permanent storage after a single-site switch. |
| [Wake](Rule30/Wake.lean) | Five bits of rolling memory, 16 simultaneous gates, two causal links and an externally recoverable history. |
| [Edges](Rule30/Edges.lean) | A finite search bound for any finite-memory observer of both outward-moving half-lines on periodic tails. |
| [FixedQueue](Rule30/FixedQueue.lean) | Fixed-site NAND queue samples, controlled flips and failures beyond the fitted horizon for queue lengths 2, 3 and 4. Length 4 uses an XOR reader. |
| [Toffoli](Rule30/Toffoli.lean) | Two ticks apply controlled-controlled-NOT to three data bits and preserve both controls. |
| [Carrier](Rule30/Carrier.lean) | A left-moving bit, two independent inputs, and an AND and persistent NAND gate. Run `python3 carrier.py` to rediscover the background. |
| [Reader](Rule30/Reader.lean) | A finite seed realizes any prescribed finite vertical trace. Coding each input bit as `b0` and ending with `11` gives a verified deletion-only reader. |
| [Stream](Rule30/Stream.lean) | Any n prescribed bits followed by ones forever can be compiled into a patch of 4n+1 cells with a fixed alternating left tail and a blank right tail. |
| [Latch](Rule30/Latch.lean) and [Tag](Rule30/Tag.lean) | `Latch.observe` verifies every sampled head and the exact halt tick, including silence between clock ticks. `Latch.correct` proves halting equivalence for any single nonempty all-ones appendant. |

### The latch construction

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

## Whole-tape search

[The pass runner](pass_search.py) tests whether one lookup table can read
every padded output slot and end marker on silent passes of the three-rule
pilot. It uses exact light cones from tick zero. It infers the table and
rejects a candidate when a single block must mean two different things.
A surviving table would still need phase and detector checks. See the
[proof plan](PROOF_PLAN.md#what-the-first-search-rules-out) for the theorem,
the scope of the sweep and the next experiment.

```sh
make pass_fast
python3 pass_search.py --width 2 --header 3 --left 4 --right 4 --tau 4
python3 pass_search.py --sweep --max-width 6 --threads 4
python3 pass_search.py --sweep --max-width 5 --context 2 --threads 4
python3 pass_search.py --smt --width 4 --tau 8 --bound 2 --passes 1 --timeout 30000
```

The head and pass runners share the [SIMD kernels](simd.hpp). Use
`--backend scalar`, `--backend avx2` or `--backend avx512` to select one.
The first command after the build finds eight assignments after the two
one-bit inputs and none after `00`. The SMT command permits arbitrary shared
exteriors over the finite light cones.

The native `--context c` option reads `c` additional cells on each side.
One decoder must work at initialization, across words and across passes.
The [context sweep](results/context.jsonl) tested one or two neighboring
cells per side at widths 2–5. At radius two, 12,688 assignments passed
every silent first pass through input length four. All failed during the
second pass. These counts include repeated representations of periods.

### Independent alarm test

```sh
make silence
python3 silence.py --threads 4
```

The [alarm sweep](results/silence.jsonl) uses eight inputs for which Lean
proves the pilot never reaches its mark. Together, these inputs produce
all 32 five-cell header patterns by tick 384 for every layout in the
[specified family](PROOF_PLAN.md#test-the-alarm-independently) with
nonalternating left periods. This excludes any fixed alarm on those
five cells, independently of the pass clock and decoder. The finite
sweep is computational evidence. The [stronger Lean theorem](PROOF_PLAN.md#rule-out-the-five-cell-header-in-lean)
uses two longer inputs to remove all constraints on the trailer and the
right period. It does not read the sweep data.

### Arbitrary shared exteriors

The [boundary search](boundary_search.py) tests all possible shared
exterior bits in the cones of the six one- and two-symbol inputs. The
[results](results/boundary.jsonl) settle both previously timed-out Z3
queries computationally. No three-bit lookup table or four-bit exact code
works for the three clocks tested at each width. Four-bit flexible
tables pass this test at all three clocks. Each saved example fails on
the longer input `000` and on the second pass of `0`.

```sh
make exterior
python3 boundary_search.py --threads 4
make replay  # optional independent cone search, requires AVX-512F
```

[The algorithm](PROOF_PLAN.md#compress-the-right-exterior) packs a temporal
trace into one integer. The separate AVX-512 check packs independent
left exteriors into lanes and evolves complete spatial cones. Neither
command needs an SMT solver.

## Bounded head search

The native runner and [Z3 model](search.py) seek a common **spatial block
code** for every input through a length bound. This differs from the
temporal compiler above. A candidate has three distinct width-w words
for 0, 1 and the end marker. Concatenate the input blocks and end marker
from site zero toward decreasing coordinates. Both periodic tails are
indexed outwards. The empty input determines the halt pattern on sites
1−d through 0, where d is the detector width.

At each multiple of the stride through the step bound, require the bit
at site zero to equal the tag head, or the halt pattern to occur if empty.
The detector is checked at **every** tick up to the first halt or the
horizon. Only the head and halt event are constrained. An exact light
cone supplies every predecessor, with no finite-ring artifacts.

```sh
python search.py --rules '11,' --width 6 --period 6 --stride 10 --detector 4
python experiments.py smt
make bench
python experiments.py sweep > results/sweep.jsonl
python experiments.py refine > results/refine.jsonl
```

The comma in `'11,'` means the two appendants are `11` and the empty word.
The SMT timeout is in milliseconds. Timeouts report `unknown`. The native
runner accepts `--backend auto|scalar|avx2|avx512`. It packs independent
candidates into 64, 256 or 512 bits and rejects batches as soon as possible.
Use `make OPENMP= fast` for a single-thread build and run with one thread.

The JSON field `tested` counts the Cartesian search space of 2^(3w+2p)
assignments for period length p, including forced and irrelevant bits.
The runner fixes mandatory initial head bits and counts unused tail bits
by multiplicity. Periods need not be minimal. The representative `code`
is deterministic for a given search. The search requires 3w+2p ≤ 63 and
enumerates all input words, so start with small bounds.

### Recorded results

The [sweep](results/sweep.jsonl) tested the two-phase program `'11,'` with
block widths 2 through 8, clock strides 1 through 12, a four-cell detector
and two six-bit periods. Each surviving parameter pair was searched again
at the next bound. A failure persists at every larger bound.

| Maximum input length | Tag steps | Parameter pairs searched | Matching assignments |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 84 | 10,035 |
| 2 | 3 | 10 | 123 |
| 3 | 4 | 3 | 0 |

The [final refinement](results/refine.jsonl) eliminates this particular
family of encodings. For instance, the [Z3 witness](results/z3.json) at
width 6 and stride 10 reads 0 instead of 1 at tick 30 on input `1`.
All reported representative witnesses are replayed in Python.
These finite searches are experimental results, with no claim of a general
impossibility theorem.

[Benchmark](results/benchmark.json) on an AMD EPYC 9V74 with GCC 14.2,
median of five runs for the width-6, stride-10 command above. Each backend
found the same two matches in a nominal space of 2^30 assignments.

| Backend | Threads | Median wall time |
| --- | ---: | ---: |
| Scalar bit slicing | 1 | 521 ms |
| AVX2 | 1 | 205 ms |
| AVX-512 | 1 | 239 ms |
| AVX-512 | 4 | 71 ms |

## What remains open

To establish Turing universality, construct an effective encoder for a
universal source and prove a relation that handles arbitrary appends,
including mixed symbols and phase changes, for unbounded time. The generic
certificate allows varying step durations and discarded information.
Its abstract function fields alone do not enforce computability or a
faithful state decoder. Those obligations must be discharged for the
specific construction. Prescribing an already computed trace would put
the computation into the encoder.

For comparison, Cook's [Rule 110 construction](https://arxiv.org/abs/0906.3248)
uses a compiler and a proof that the encoded structures compose indefinitely.

## A separate question about the center column

With a single black cell on an otherwise blank line, could that cell
eventually repeat forever? [The center column notes](CENTER.md) give
necessary conditions for any proposed period and kernel-checked exclusions
for 50 particular repeating words, including all their rotations. The [latest bounds](HIGH_NOTES.md) require
at least `k+3` zeros for every period of length at least `24 × 3^k`.
For either symbol, fixing an upper limit on how often it appears also
bounds the period length. Eventual alternation and the general question
remain open here.

## Running the site locally

For offline use, extract [the ZIP](docs/rule30-lab.zip) and open the single
HTML file. The simulator, fonts, inputs and interactive lessons are
self-contained. The source links, recording and PDF open online.

To run directly from this repository, serve the static [docs](docs) folder with `python3 -m http.server 3000 --directory docs`.
No build step or server computation is required. The browser uses a
WebAssembly SIMD kernel for larger runs. An equivalent JavaScript path
works without SIMD. The [build notes](paper/README.md) explain how to
regenerate the kernel and the offline archive.
GitHub Pages serves this folder from `main`. The local fonts include their licenses.

Run `make site-check` with Node.js 20+ to compare JavaScript with the Python
encoders and exact physical cones. `make site-browser` also exercises the UI
with Chromium and the Playwright Node module available to Node. Set
`CHROMIUM_PATH` for a nonstandard system browser location. To exercise the
deployed project path, run `node tests/site_browser.cjs https://rule30.computer/`.

The [whitepaper and recording sources](paper/README.md) include reproduction instructions.
