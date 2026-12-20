import {currentProofs,currentRevision} from "./current-proofs.mjs";
export {currentRevision};
import {counterGroups,counterRevision} from "./two-counter-notes.mjs";
import {haltRevision,haltResults,simulationResults} from "./halt-notes.mjs";
import {controllerTitles} from "./controller-notes.mjs";
import {growthNotes,growthRevision} from "./growth-notes.mjs";
// Pin the checked claims to their source. New results get their own revision.
export const revision="32127e8a22d127e56654c13a6619ab5bd1cba381";
export const programRevision="e6bf15445ec95d8a9d002dd9975da1c409c8a382";
export const queueRevision="2e047bbcde1ccc6d5cd662333e0be10f1a266532";
export const loopRevision="45c4363c2fcb6db56f7223c619a9125bbc6d9381";
export const packetRevision="85934f751039dade839fa26532f82f4d7e811025";
export const movingRevision="1035cb3f04c3f5d693b448eda4bf05fc1fb2d388";
export const weightedRevision="b580b3b645eff1b210953c443d70d64dec397c36";
export const boundsRevision="dbf9c06c01d6830c6d92c534a3f6f4d6ce40e84a";
export const wakeRevision="822da64ed0708a490e2be2bbcf4b311cdfb13d0d";
export const phaseRevision=wakeRevision;
export const clockRevision="9212d8dfc3f6c3a1a07b6966d00d41afd7beedb3";
export const zeroRevision="b18dd2cc0bf239e072d0f5d320af9ea73a01fd91";
export const addRevision="81a3ee0f7b3f65891498971bff481f3eacef6ac7";
export const polynomialRevision="7d920b11638045f7de1e9384d8176d95192d7936";
export const labRevision="b2ed387a180977059a7186867704ec9947c1af01";
export const branchRevision="dfdb186def02067b3b55a74d91a0da8d129005e0";
export const centerRevision="828545f05e3e86d03a55e95b8f0ec5eb9cee8676";
export const returnRevision="f2c76dbc12c43a1ba325641c85f3d643a8d0994d";
export const storageRevision="ea68d3e0fdd606458adda92fc952562cbf4650ac";
export const memoryRevision="1205851d8cc546f7ddc8695a34aa09c2984818a2";
const home="https://github.com/skryl/rule30";
const lines={
  "Register.computer":165,"Register.table":112,"Commands.restore":66,"Commands.scan":280,
  "Nand.checkpoint":69,"Nand.output":118,"Nand.load_spec":13,"Gate.nand":166,"Word.gate":31,
  "Wire.tape":86,"Counter.clock":45,"Fanout.recoverLeft":244,"Fanout.recoverRight":59,
  "Target.reach_iff":175,"Construction.correct":269,"Probe.correct":75,"Header.no_construction":194,
};
export function proof(file,name,rev=revision,line=lines[name]) {
  return '<a class="source" href="'+home+'/blob/'+rev+'/Rule30/'+file+'.lean'+(line?"#L"+line:"")+'">Lean proof'+(line?" · line "+line:"")+' →</a>';
}
export const experiments={
  nand:{
    title:"NAND chain", bits:"11010011", rate:6, keys:["Pulse","Data"], label:"2–32 bits",
    hint:"A NAND gate takes seven ticks. Each new operand arrives in five ticks. Jump a checkpoint to see the handoff.",
    head:"How can one gate read a whole word?",
    text:"NAND the first two bits. Each gate clears A and leaves the running result in B. The next five pulses load A with another bit. Repeat until the last operand. One final pulse passes the result to a moving signal that can be read every four ticks.",
    math:"Load 0 with 00222 or 1 with 00012, starting with A = 0. On tick t = 7 + 12j, site 8 − t holds the fold through j further operands. For m extra operands, read the final value at every t = 8 + 12m + 4k.",
    sources:[["Nand","Nand.load_spec"],["Nand","Nand.checkpoint"],["Nand","Nand.output"]]
  },
  unary:{
    title:"Accumulator", bits:"00101101", rate:1, keys:["Pulse","Bit"], label:"2–64 bits",
    hint:"Start with the first bit. Each remaining bit selects a one-tick action using the chosen gate. Try XOR for running parity.",
    head:"Four pulses, four possible actions",
    text:"One bit can stay as it is, flip, become one or become zero. The compiler chooses an action from the gate and the next input bit. Try NAND with alternating bits to see both inversion and setting.",
    math:"The pair (u, v) represents pulse u + 2v and updates x to u XOR (v OR x). Digits 0, 1, 2 and 3 mean hold, invert, set and clear. Site 1 − t contains the running fold after t pulses.",
    sources:[["Commands","Commands.scan"]]
  },
  carrier:{
    title:"AND & NAND", bits:"11", rate:2, keys:["Input","Reader"], label:"AB",
    hint:"The two input sites meet at the reader on tick 4. The first NAND sample is at tick 7. Skip ahead to see it again.",
    head:"A result that stays readable",
    text:"Two input bits replace sites on a period-28 background. The first read gives AND, then a moving reader sees NAND every four ticks. Try all four input pairs.",
    math:"The AND at site 4 on tick 4 equals A ∧ B. At tick 7 + 4k, site 1 − 4k is ¬(A ∧ B), regardless of the cells beyond site 8.",
    sources:[["Carrier","Gate.nand"]]
  },
  toffoli:{
    title:"Toffoli", bits:"011", rate:1.5, keys:["Controls + spacer","Target"], label:"XAB",
    hint:"The green target X flips every two ticks if both controls are one. Try 010 and watch it stay fixed.",
    head:"A reversible gate moving right",
    text:"Initialize three independent bits X, A and B with a fixed one between the controls. The first application flips X conditionally. The second restores the original data. A blank right tail allows indefinite repetition.",
    math:"On x a 1 b 0000 the data after two ticks are (x XOR (a AND b)) a 1 b, shifted two sites right. The identity applies with arbitrary exterior bits. Each further gate uses four more initial zeros.",
    sources:[["Toffoli","Word.gate"],["Toffoli","Toffoli.periodic"]]
  },
  wire:{
    title:"Data wire", bits:"01011", rate:18, keys:["","Reader",false], label:"1–16 bits",
    hint:"Watch the nine fixed green sites. A bit arrives every 48 ticks, followed by a blank symbol. Jump between readings.",
    head:"A message with a fixed reader",
    text:"Each symbol is a different arrangement of three tiles. Each tile moves exactly twelve sites right in twelve ticks. A detector distinguishes 0, 1 and blank with silence between reads. An arbitrary finite message can pass through unchanged.",
    math:"Sites 26–34 show 000000100 for 0, 001111110 for 1 and 001110000 for blank. The three patterns occur only on ticks 48n. Once the message passes, this encoding gives an eventually periodic trace at every stationary window.",
    sources:[["WireEncoding","Wire.tape"],["WireEncoding","Wire.bounded"]]
  },
  counter:{
    title:"Counter", bits:"010", rate:1.5, keys:["","Taps"], label:"1–4 bits",
    hint:"Each additional tap doubles the period. The tap pattern visits every possible word once per cycle. The number shown is the phase.",
    head:"Where a clock comes from",
    text:"The left edge of a single one on a blank background generates clocks at different depths. Pick a late phase that shows the requested tap values. Each tick advances the phase by one.",
    math:"The first four taps occur at offsets 3, 8, 29 and 400 in the left-moving frame. Tap i flips after 2ⁱ steps and earlier taps are unchanged. This proves existence at every precision. The simulator limits the width because spacing grows rapidly.",
    sources:[["Counter","Counter.clock"],["Counter","Counter.scan"]]
  },
  copies:{
    title:"Two-way copy", bits:"0110", rate:15, keys:["Right block","Left taps",false], label:"1–4 bits",
    hint:"Each reader uses its own cells and the tick count. Jump to the first time the windows are disjoint. Both still decode the initial word.",
    head:"Two readers, one initial patch",
    text:"The left reader undoes the clock phase using just the taps. The right reader reverses its block tick by tick using the known blank tail. Neither decoder reads the growing region between them.",
    math:"For width W the left window is [−t, W−1−t] and the right window is [t, W−1+t]. The windows are disjoint once 2t ≥ W. The four-bit example starts with 401 cells. The two recovered messages can agree while the raw blocks differ.",
    sources:[["Fanout","Fanout.recoverLeft"],["RightDecode","Fanout.recoverRight"]]
  }
};

// Group the original Lean citations with the question each one addresses.
// The simulator and this index share the same readback descriptions and links.
export const proofRevision=haltRevision;
function lab(mode,t,label,index=0,description) {
  const [file,name,line]=growthNotes[mode][5+index];
  const note=description??(mode==="storecmd"?
    "Each completed step leaves a record in the right word. Given the step count, it uniquely determines the original word and the instructions, including clears.":
    controllerTitles[mode][1]);
  return [label??controllerTitles[mode][0],note,[file,name,growthRevision,line],
    "circuits?demo=growth&mode="+mode+"&t="+t];
}

export const approaches=[
  {
    id:"tags", name:"Cyclic tag systems", short:"Cyclic tag systems",
    gap:"External reader required",
    summary:"An eight-phase bit now reaches a running counter and can decide a write. To repeat the full source computation, an external process still loads each new queue. The five-rule source can write programmed responses for any chosen finite number of rounds.",
    needs:[
      ["Feed the output back", "Route the expanded letters in order and repeat the cycle without an external reader or a preset stopping point."],
      ["Keep the queue in the cells", "Maintain the order, phase and changing length for arbitrarily many operations without externally supplied addresses."],
      ["Keep the receiver quiet between commands", "Extend the proof of silence on one board to startup, every transfer and all nonhalting runs."],
      ["Deliver a halt after any number of steps", "Show that the decisive letter reaches one fixed detector, even when the queue has grown without bound."],
    ],
    groups:[
      ...currentProofs.tags,
      ...haltResults,
      ["A queue and its moving readers",[
        ["A continuous queue halt test","After setup, check every tick whether one external walker is at the origin and the front pair differs from 01. This detects an empty queue exactly. Steering the walkers still takes unbounded positions.",["ForwardWitness","ForwardWitness.correct",proofRevision,71]],
        ["A queue halt in one pair reading","At a return chosen by external clocks, the two front cells differ from 01 exactly when the queue is empty. The clocks retain positions that can grow without bound.",["ForwardKnock","ForwardKnock.correct",proofRevision,65]],
        ["Two samples detect the last contact","A change from a pair other than 01 to 01 at two specified returns detects empty tape for any program. The separation between the readings can grow.",["ForwardBeat","ForwardBeat.correct",proofRevision,66]],
        ["One pair with three timing walkers","One pair reads every command and both kinds of halt. After a write the next opening lies deeper in the row. Three external walkers signal their returns to the origin.",["CompassAxleAlarm","Axle.correct",proofRevision,112]],
        ["The head meets the write marker","Two pairs meet at the end of a read exactly when the front reaches the end of the tape. Four timing walkers steer the measurement.",["ForwardRhythm","ForwardRhythm.touch",proofRevision,37]],
        ["One pair with four timing walkers","One pair reads the header and stays on the same trajectory. After a write, a deeper opening represents the surviving tape with the new symbols in place.",["CompassWinchAlarm","Winch.correct",proofRevision,48]],
        ["The same pair reads and times writes","A temporary scout travels from the moving source. The pair can restart after a separate timing walker reaches its origin. Internal scans never report a halt.",["ForwardSolo","ForwardSolo.correct",proofRevision,55]],
        ["Follow the first unused tape digit","A moving pair tracks the next available digit. Each appended bit moves the pair three ranks deeper. The pair stays on the same rays if the command emits nothing.",["ForwardEdge","ForwardEdge.correct",proofRevision,52]],
        ["A cyclic tag queue with an observer","For any table and tape, one orbit supplies the head, append and new tape at each return. An external reader selects those times and remembers a moving band. The marked instruction test is exact at those returns.",["CompassQueueMarked","marked",growthRevision,70],"circuits?demo=growth&mode=tagqueue&word=10&state=1&t=65792"],
        ["A physical signal completes an append","Two cells 143 sites apart first differ at exactly the return tick. An external reader still finds the end of the tape and chooses the sensor locations.",["CompassBeamProbe","Beam.loaded",growthRevision,41]],
      ]],
      ["Detecting a marked command",[
        ["One pair follows the command gate in real time","A moving pair, temporary scout and timing walker find the three-tick readings. The proof covers any fixed program and input. A shared controller coordinates the sensors.",["ForwardBell","Route.correct",proofRevision,53]],
        ["Three ticks distinguish five command states","At a genuine instruction, one column reads 000 for empty, 001 or 011 for an ordinary bit, and 010 or 100 for a marked bit. An unfiltered 100 can also occur outside an instruction.",["CompassBellTrio","Trio.reading",proofRevision,25]],
        ["Recover the tape on the output row","At the output tick of a genuine command, the span of the row determines the complete program, current phase and tape. The proof assumes the right tick has been found.",["CompassBellOutput","Bell.onPulse",proofRevision,52]],
        ["A one-tick mark gate for any cyclic tag program","The command gate works with any number of instructions. The patch encodes the program and tape. One tick after each recognized start, one cell gives the exact mark. It also pulses between commands.",["CompassBellSignal","Bell.visible",growthRevision,16],"circuits?demo=growth&mode=bell&t=1671969"],
        ["Three heads read the command gate at the same time","All three heads read the current row. They verify the gate on every genuine instruction, including those that consume new data. Two head positions and the distance scanned in one row can grow without bound.",["CompassBellSyncVisit","Sync.detection",growthRevision,120]],
        ["Which pulses count?","Two forward cursors can follow the instructions of any fixed program for this gate on any input. One follows the head and the other advances six records per appended bit. The separation in time can grow without bound.",["CompassBellDuetVisit","detection",growthRevision,122]],
        ["A one-cell mark at valid instruction boundaries","At launches of a three-entry cyclic tag program, single cells signal the head, emptiness and each instruction on a one. The mark lights between instructions too. Distinguishing launches still requires an external reader.",["CompassRingRun","pilot",growthRevision,76],"circuits?demo=growth&mode=tagmark&t=4704"],
        ["A clock beside the growing register","One of thirteen locations holds its value for a tick while twelve flip. A single moving site also presents all thirteen choices in sequence.",["WatchHeadPilotSerial","serial",growthRevision,29]],
        ["Two cursors recognize a nonregular example","On one four-entry table, two forward cursors can decide the mark for every input. They remember the deepest blank and deepest disagreement. The two depths and the distance between cursors have no fixed limit.",["CompassBellHalfTandem","Shift.correct",growthRevision,109]],
      ]],
      ["Halt flags, physical alarms and source programs",[
        ["One retained position tracks the halt flag","Two heads follow every compiled flag program. Only one position persists between ticks, but the horizontal scan within a row can be arbitrarily long.",["CompassCaliperAlarm","Caliper.exact",proofRevision,78]],
        ["A program can write its own halt flag","Compile each bit as that bit followed by three zeros. The first marked one writes 0110. Its adjacent ones persist in the logical queue. Reading a flag creates two more copies. The small demonstration tests physical storage at one address.",["CompassSirenPhysical","Siren.detectsPair",growthRevision,66],"circuits?demo=growth&mode=siren&t=79873"],
        ["A low bit on the first flag write","An external reader can report the first marked write on a single pass over the evolving rows. It tracks one position and a signed counter, and can scan an arbitrarily wide band.",["CompassSwingAlarm","Swing.exact",growthRevision,54]],
        ["A flag can report again","The two adjacent ones can be read from the generated queue arbitrarily late. Only main symbol reads count. The reader must separate them from internal searches.",["CompassSwingTwin","Swing.paired",growthRevision,63]],
        ["A stationary alarm after growth","For every input to the one-rule program that writes 011, a modified queue reports 01 at sites 0 and 1 exactly when the tape empties. The encoder chooses the number of earlier growth commands in advance.",["CompassQueueMaskCode","Mask.exact",growthRevision,34]],
        ["A prescribed read controls a stationary alarm","In this one-bit example the rule writes 1. Sites 0 and 1 report exactly when the tape eventually empties. A prepared contact samples the queue after a generated symbol has been read.",["CompassQueueStationChoice","Station.exact",growthRevision,111],"circuits?demo=growth&mode=qcontact&t=134155"],
        ["Reduction to complete tape passes","Replace individual cyclic tag steps with a pass over the old tape. Padding preserves the order of real bits and the reachability of a marked instruction. This proves a fact about the source computation.",["Plan/Pass","Target.reach_iff"]],
      ]],
      ["Limits of the current encodings",[
        ["Why finite memory cannot filter the moving pulses","For one fixed program in the queue encoding and all programs in the command-gate encoding, any computable reader retaining finitely many states between observations of the entire moving row has a decidable alarm language. An absolute site supplies different information.",["CookMonitorQueue","Monitor.bell",growthRevision,38]],
        ["Why a free halting word fails on these two queues","For a given program, all inputs produce exactly the same spatial words and single-cell time sequences of every finite length. Their positions and times can differ. A detector tied to one location remains possible.",["CookQueue","Cook.ring",growthRevision,28],"circuits?demo=growth&mode=tagmark&word=000&t=4704"],
        ["Read an entire command from a single row","Two absolute edge positions encode the initial tape and a possible history. A reader checks that history and samples one gate bit. The test works on every tick without previous readings. The history check can grow without bound.",["CompassSealAlarm","Seal.detects",growthRevision,45]],
        ["Can the edges alone certify computation?","The raw gate bit repeats every 13 ticks. A solid block expanding over a static stripe gives the same two edge positions and the same bit. The external history check accepts the same commands on both systems.",["CompassSealControl","identical",growthRevision,30]],
        ["Why the current moving row is insufficient","In this encoding the trajectory of a nonhalting input contains the whole future of a halting input. No predicate of the current moving row alone, applied at every tick, can recognize all empty-tape halts.",["CompassQueueBoundary","noMovingTest",growthRevision,35]],
        ["How much must a reader remember?","After the three-entry reader scans to the end, different prefixes can give identical moving rows. To restore n arbitrary prefix bits from this row and a saved state takes at least 2ⁿ states. A cursor can store that information in its position.",["CompassShuttleMemory","Shuttle.memory",growthRevision,47]],
        ["All the history at the moving edge can be insufficient","Pick any depth to the left of the moving origin. Two tapes agree forever on all sites from that depth to the right, yet only one reaches the marked instruction.",["CompassRingWindow","Window.noReader",growthRevision,122]],
        ["Three instructions have a decidable marked language","For every three-entry cyclic tag table we can decide whether it ever reads a one at a designated phase. A separate classification tells when a finite automaton reading the input suffices.",["CompassClassTest","classification",growthRevision,51]],
      ]],
      ["Timing the queue reader",[
        ["A temporary scout finds a longer blank run","Each probe compares two current cells with help from a fresh pair arriving from the source. This removes the two explicit counts of distances on each lane.",["ForwardScout","ForwardScout.correct",proofRevision,25]],
        ["Read a program with two moving pairs","Even the initial program header can be read from adjacent cells on the current row. External counts and a timing position still choose later samples.",["ForwardLocal","ForwardLocal.correct",proofRevision,55]],
        ["Three timing walkers per search","A pair and three walkers can find the next longer blank run using only local readings and returns to fixed origins. Two such searches and one additional timer suffice for any program.",["CompassTridentAlarm","Trident.equiv",proofRevision,62]],
        ["Track the marker without restarting the probes","Two probes keep moving. The timing walkers can detect meetings and returns to their own origins. Their positions remain unbounded external storage.",["CompassTrestleAlarm","Trestle.correct",proofRevision,68]],
        ["Follow a queue with two pulse timers","A traveling pair of cells tracks a returning one. A second pair can supply the initial scale. The observer uses two growing timers and can follow arbitrary cyclic tag programs without saving a tape copy.",["ForwardPulse","marked",growthRevision,91]],
        ["Two simultaneous observations on a queue","Two adjacent pairs of cells can follow arbitrary queue programs in real time with help from a walker that recognizes its origin and a test of the remaining suffix.",["ForwardBounce","ForwardBounce.marked",growthRevision,95]],
      ]],
    ],
    notes:[
      '<details><summary>What would count as a halt?</summary><p>In Cook’s Rule 110 construction, moving data protect the stationary tape. A halt cuts off the supply and allows a distinctive collision. The 14 bits 01101001101000 then appear somewhere in a row. No instruction clock is needed.</p><p>On two earlier queue layouts each input starts at a different point on the same moving trajectory for a given program. Every local word comes back. A detector at a specific site could still use the differences in timing and position.</p><a class="source" href="'+home+'/blob/'+growthRevision+'/COOK.md">Read the proof →</a><a class="source" href="https://arxiv.org/pdf/0906.3248#page=1">Cook’s compiler →</a></details>',
      '<details><summary>Could we just track the tape edges?</summary><p>The gate’s outer edges move one site outward per tick, whatever the program does. A solid expanding block over a repeating stripe has exactly the same edge positions and gate readings. A reader that recovers the program and verifies its history from those distances will even accept the same answers on the block.</p><p>The end of the logical queue is different. Writes move it, and the first flag changes a cell at a known offset from the old end. We can track that end with external memory. The goal is a signal we can trust by looking at the cells themselves.</p><a class="source" href="'+home+'/blob/'+growthRevision+'/COMPASS_SEAL_CONTROL.md">The block experiment →</a><a class="source" href="'+home+'/blob/'+growthRevision+'/COMPASS_SWING.md">Following the flag →</a></details>',
      '<details><summary>Which theorem gives the source its power?</summary><p>Two unbounded counters with increments, conditional decrements and jumps can simulate a universal machine. See Minsky, <i>Computation: Finite and Infinite Machines</i>, chapter 14, theorem 14.1-1. Lean proves the reduction from these instructions to eight cyclic tag rules. The classical source universality theorem is cited separately.</p><a class="source" href="https://github.com/skryl/rule30/blob/main/research/double_relay_bobbin_track/overview/README.md">Eight-phase compiler →</a></details>',
      '<details><summary>Compare with Rule 110</summary><p>Cook’s construction compiles a universal computation into a periodic setting and shows its interactions compose indefinitely. The external test for Rule 30 uses the width to select a test. Cook’s 14-cell word can be recognized wherever it appears, without measuring the row. On every padded eight-rule Rule 30 seed, all words of that size already occur by tick 491.</p><a class="source" href="https://arxiv.org/abs/0906.3248">Cook on Rule 110 →</a></details>',
    ],
  },

  {
    id:"complexity", name:"Computational complexity", short:"Complexity",
    gap:"Reuse memory at larger depths",
    summary:"One ordinary Rule 30 row can evaluate any NC¹ circuit. These circuits have gates with at most two inputs and a number of layers that grows logarithmically. Only constants and copies of the original input bits go into the row. A separate result evaluates quantified formulas in one orbit from a small description of an exponentially long row. At a known tick, the center cell gives the answer. This proves an NC¹ lower bound for prediction. Direct simulation gives a polynomial-time upper bound.",
    needs:[
      ["Scale the working memory", "A physical scanner handles ten states. Find codes for growing numbers of states while keeping each initial cell independent of all but one input. Polynomial-width branching programs would let us simulate deterministic logspace."],
      ["Share results at greater depths", "Allow later operations to use a computed value without rebuilding the entire computation behind it. Aim for polynomial cost for general circuits and a logspace reduction for P-hardness."],
      ["Run without a deadline", "Maintain memory and choose the next instruction indefinitely, starting from a finite change between fixed periodic backgrounds. Let a local alarm on that same orbit detect halting."],
    ],
    groups:[...currentProofs.complexity],
    notes:[
      '<details><summary>Which classes come next?</summary><p>For ordinary rows the next targets are L (a logarithmic amount of working memory), NL (directed reachability), NC² and deeper parallel circuits, then P (general polynomial-time circuits). A <a href="https://github.com/skryl/rule30/blob/main/research/general/grid_revisit/MAJORITY_TREE.md">tree of lookups</a> works when each branch has its own copy. To reach L, the same state must be usable from many incoming paths without expanding all their histories.</p><p>For PSPACE we also study runs with more time than a polynomial allows. Turing universality asks a different question. Can an unbounded computation signal its own halt?</p></details>',
      '<details><summary>What fits in NC¹?</summary><p>Examples include integer addition, comparison, multiplication and evaluating a Boolean formula given as input. The standard inclusions also cover AC⁰, ACC⁰ and TC⁰. A given physical implementation can be large. The point of the bound is how the required size grows.</p></details>',
      '<details><summary>How can five states handle a circuit?</summary><p>The circuit becomes a sequence of permutations. Some are selected by single input bits. An AND uses a sequence that cancels whenever either input is false. Equal costs keep the answer at the same cell and time for every assignment. See <a href="https://doi.org/10.1016/0022-0000(89)90037-8">Barrington’s construction</a> and the <a href="https://github.com/skryl/rule30/blob/main/research/general/complexity/POSITIVE.md">one-pin realization and replay</a>.</p></details>',
      '<details><summary>How is a countdown different from a permutation?</summary><p>The five-state machine uses permutations, so different states remain distinct. The scan can merge states and make the next choice from a computed count. It works at widths three, six and ten. On all eight inputs of a three-state parity example, the orbit made all nine decisions correctly. But 221,914 starting cells depended on more than one input bit. A logspace lower bound still needs efficient wiring and a count range that grows with the program. See the <a href="https://github.com/skryl/rule30/blob/main/research/general/complexity/SWEEP.md">scan, replay and wiring limits</a>.</p></details>',
      '<details><summary>How can a program read its own results?</summary><p>Three separate constructions illustrate the difference. A <a href="https://github.com/skryl/rule30/blob/main/research/general/complexity/DRIFT.md">ten-state scanner</a> changes its next destination using a live count. A <a href="https://github.com/skryl/rule30/blob/main/research/general/lamp_stop/CARRIER29_SELECT.md">three-entry table</a> turns a count into a fresh address for another lookup. A <a href="https://github.com/skryl/rule30/blob/main/research/track/spool/spindle_axle_dial_meter_west_quad_cross.md">two-bit register</a> runs all 256 possible updates and can repeat a block indefinitely. These are different machines. None yet has a growing store of independently usable bits and an autonomous halt signal.</p></details>',
      '<details><summary>How much work is in a compressed row?</summary><p>Read each address through a sequence of small tables to select one of four fixed fields. For these rows prediction is P-complete if addresses are read high digits first and PSPACE-complete if read low digits first. The table size is small. The actual starting row and runtime can be exponential. See the <a href="https://github.com/skryl/rule30/blob/main/research/general/complexity/ADDRESSED.md">construction and bounds</a>.</p></details>',
      '<details><summary>What can Bobbin do with an explicit queue?</summary><p>Five fixed tag rules can evaluate a circuit with shared gates in polynomial time. A true result empties the queue. A false result enters a five-command loop. See the <a href="https://github.com/skryl/rule30/blob/main/research/bobbin/logic_return/Processor.md">NAND and XOR runs</a>. A physical Rule 30 alarm triggered by those queues is still missing.</p></details>',
      '<details><summary>What does a single run prove?</summary><p>A single explicit row gives one answer at a chosen time. Quantified games over many starts and predictions from compressed queues are different problems. They have stronger bounds under different input rules. See the <a href="https://github.com/skryl/rule30/blob/main/research/general/complexity/README.md">comparison of assumptions</a>.</p></details>',
      '<details><summary>Does this prove universality?</summary><p>No. The circuit compiler knows the number of layers before it builds a row. For Turing universality we need the machine itself to continue taking steps until it halts, even when no stopping time can be computed in advance.</p></details>',
    ],
  },

  {
    id:"simulation", name:"Simulation", short:"Simulation",
    gap:"Continue past a chosen depth",
    summary:"A four-cell Rule 110 ring runs indefinitely. A blank tile and one other tile face a sharp limit. Starting with a single high, the shortest width above one equals the full span of the row at every positive tick.",
    needs:[
      ["Start from the program", "Encode the input between fixed periodic backgrounds without specifying a stopping time. The simulation currently needs more copies of the raw input for each extra generation."],
      ["Reuse generated rows", "Feed each new value to the neighboring updates that need it. Prove the same layout works at the next step as the active region grows. The cells can arrive at different ticks."],
      ["Recognize a halt", "Make a fixed local signal report Cook’s halt event, and prove that it stays absent on every nonhalting input. An external reader assembling scattered samples cannot supply this step."],
    ],
    groups:[...currentProofs.simulation,...simulationResults],
    notes:[
      '<details><summary>What if we allow irregular spacing?</summary><p>Let identical nonoverlapping copies of a word cover every high, with as many zeros between copies as needed. Starting from a single high, there are just two exceptions to the full-width rule. At ticks 3 and 7, the word <code>11</code> works at offsets 0, 3, 5 and at offsets 0, 3, 5, 9, 11, 13 respectively.</p><p>At age t ≥ 17, some seed of width B can still do this exactly when 2t ≤ B, plus two more ticks if B has remainder 2 modulo 3. There are only two families beyond the baseline. Of all 35-cell seeds, exactly two work at tick 18, one at 19 and none at 20. This result leaves overlapping representations and local readouts open.</p><a class="source" href="https://github.com/skryl/rule30/blob/f8e1374679b538f2867e8e6fc165a991f6102ed3/research/general/block_codes/COPIES.md">Try both seeds →</a></details>',
      '<details><summary>Does the sixteen-rule theorem rule out a Rule 110 simulation?</summary><p>It rules out one shortcut. Divide any row into equal blocks and give each block a label. Can the labels alone predict the labels one or more ticks later? For Rule 30 and fifteen other elementary rules, this works only if every block gets the same label or every distinct block gets its own label. The test includes rows a compiler might never use. A simulation restricted to carefully encoded programs can still work.</p><a class="source" href="https://github.com/skryl/rule30/blob/7193eca127bd2ce95c4085225e72a38817778010/research/general/block_codes/SIXTEEN.md">See the classification of all 256 rules →</a> <a class="source" href="https://github.com/WolframInstitute/Rule30PrizeKit/pull/614">Cappallo’s earlier Rule 30 proof →</a></details>',
      '<details><summary>What if we use just two legal words?</summary><p>Take tiles of the same width, one blank and one containing a high. Require the tiles to cover the entire line. From one high, the occupied region is 2t+1 cells wide at tick t. The smallest tile width above one is exactly 2t+1 for every t ≥ 1. The word and alignment may change each tick. From any finite seed spanning B cells, the corresponding answer is B+2t once 2t exceeds B+30.</p><p>This result concerns individual rows of one run. Cappallo’s earlier closure theorem asks whether all sequences of allowed tiles remain legal. Larger alphabets, local windows and nonblank western backgrounds offer other possibilities.</p><a class="source" href="https://github.com/skryl/rule30/blob/3a46716231a49d0df36041861d1d98820849e1f5/research/general/block_codes/BLANK_WIDTH.md">See the width proof →</a> <a class="source" href="https://github.com/WolframInstitute/Rule30PrizeKit/pull/724">Earlier closure theorem →</a></details>',
      '<details><summary>Why can’t we just make the ring wider?</summary><p>Some Rule 110 inputs have the same next row. Rule 30 keeps their rightmost physical difference moving east. At the current ring speed a clean return has at most eight bits of history outside its packet. Twenty logical cells can have 277 histories for the same output, more than eight bits can hold. The bound applies to a synchronized return to a unique code. It leaves room for slower steps, stored history and different layouts.</p><a class="source" href="https://github.com/skryl/rule30/blob/b723ba5a4343c38afdcef7d144c3057aa9a5279e/SIMULATION110_CAPACITY.md">Read the bound →</a></details>',
      '<details><summary>How can one row be spread across many ticks?</summary><p>Think of a loop visiting array elements. At each scheduled place and time, one Rule 30 cell holds an answer. The simulator puts those answers in order so you can see the whole Rule 110 row. It never writes that assembled row back into the simulation.</p></details>',
      '<details><summary>Why doesn’t any chosen depth suffice?</summary><p>Choose a depth of 100 and the compiler can build a run to that depth. If the program halts at 101, that run need not reach the halt. We need one initialization that keeps working without a bound. The repeating three-cell strip can run forever but has only eight possible logical rows.</p></details>',
      '<details><summary>External theorem · Rule 110 universality</summary><p>Matthew Cook showed that periodic backgrounds and a finite program region suffice for universal computation in Rule 110. His construction supplies a distinctive local halt pattern. Our Lean results verify parts of the Rule 30 simulation. The transfer of the full computation and its halt condition is open.</p><a class="source" href="https://arxiv.org/abs/0906.3248">Cook’s construction →</a></details>',
    ],
  },

  {
    id:"counters", name:"Two-counter machines", short:"Two-counter machines",
    gap:"Repeat physical transfers",
    summary:"Five input cells can start an infinite train of alarms. A separate 25-cell detector catches a break in a clock. We still need to connect a universal program to a detector on the same orbit.",
    needs:[
      ["Reuse both writes", "Feed the zero tests into a physical controller that can still use both unbounded counts after the branch."],
      ["Let the program choose", "Allow arbitrary successive choices of register and operation without assuming a repeating schedule or a fixed time limit."],
      ["Keep one halt detector", "For a universal program, construct the finite input effectively and prove that the same stationary detector reports exactly its halts."],
    ],
    groups:[
      ...currentProofs.counters,
      ...counterGroups,
      ["Independent counts and comparisons",[
        ["Two counts control a stationary response","Two independent countdowns compete. Their order selects whether a separate bit reaches a later NAND. A fixed alarm distinguishes equal counts from unequal ones.",["TransitGaugeAlarm","Gauge.exact",proofRevision,61]],
        ["Walk through every pair of natural numbers","Every 24 ticks one amount changes by one. Every pair occurs infinitely often. One increasing rank fixes the order.",["WatchHeadWalkDecode","Machine.visits",growthRevision,73],"circuits?demo=growth&mode=walk&t=144"],
        ["Read the changed pair again","Compare two amounts. A larger U makes V grow by one. Equal values increase U by one or two. Each visit tests the actual changed pair. After the first tie the gap is at most two.",["WatchHeadEquityRepeat","Engine.unbounded",growthRevision,66],"circuits?demo=growth&mode=equity&t=3912"],
        ["A comparison controls a fifth amount","A comparison of the entire changed amounts selects whether a fifth amount grows. The same comparison is retained on later visits.",["WatchHeadFeedRepeat","update",growthRevision,59]],
        ["Both amounts keep growing during comparison","Every eight ticks one number increases and the other stays intact. A comparison of the first updated pair controls a separate write. It repeats at larger values with the same difference. The order of increments alternates.",["WatchHeadRenewReturn","Input.full",growthRevision,88],"circuits?demo=growth&mode=renew&t=2089"],
        ["A zero flag drives a second count","Every zero of a countdown starts a new increment. Any pair of amounts occurs at arbitrarily great depths and arbitrarily late times. All levels still share a single count.",["CompassTallyLevels","Board.allPairs",growthRevision,96]],
        ["Transfer units and reverse at zero","Two balances trade units until the sender empties. The roles then reverse. An unbounded register counts laps, while the total of the two balances stays fixed.",["WatchHeadSplitWalk","HeadSplit.simulation",growthRevision,41]],
        ["A zero branch on the updated registers","Every 64 ticks a two-bit register counts down modulo four. When it starts at zero, a signed register also steps down by one. Both new values feed the next operation. The pair acts as one countdown.",["CompassBorrowUse","Borrow.command",growthRevision,53]],
        ["A zero flag controls a second register","Subtract one from A. If A was zero, preserve B bit for bit. Otherwise decrement B. Both words can have any positive width. The operations wrap at zero, and later sweeps replay the same calculation.",["ForwardBorrow","Borrow.machine",growthRevision,35]],
        lab("junction",4141,"Compare two unbounded lengths"),
        lab("eqcounter",4983,"An equality bit starts a counter"),
        lab("counted",684,"Two countdowns reach the same programmable register"),
        lab("duplex",930,"Detect zero in either counting direction"),
        ["A signed counter reverses itself","A parity bit and a stored bit select the direction. A fixed detector identifies visits to zero. The directions repeat after four steps, so high digits cannot control the next operation.",["CompassSwitchAlarm","Switch.alarm.exact",growthRevision,86]],
      ]],
      ["Counting, zero tests and branches",[
        ["A zero test starts another computation","A one-tick adapter gives the next Boolean instruction its control bit. A second count can run while the first is still draining. Every stage uses fresh space in the initial row.",["WatchHeadForkCompiler","HeadFork.transmitted",proofRevision,26]],
        ["A running balance reports its first zero","Each Boolean instruction changes a balance by one. A nine-cell window on a fixed moving path reports the first zero, including arbitrarily late visits.",["WatchHeadGaugeInstall","HeadGauge.correct",proofRevision,70]],
        ["Send a zero result to site zero","A growing register can send its value after any finite command word to a stationary alarm. The first report occurs exactly when the resulting count is zero. The test is prepared for one comparison.",["MotorEchoZero","Counter.zero_input",proofRevision,91]],
        ["Read the initial count at one fixed site","The eight most recent readings of site 7 suffice to test whether the initial pair differs from (1, 0). The report can come arbitrarily late.",["TransitSingleWindow","Single.exact",proofRevision,100]],
        ["A moving detector recognizes underflow","A fixed observation path detects a first attempted decrement below zero or a guarded test at zero. The finite instruction sequence is supplied in the input.",["Quad/GliderGuardRead","Guard.detects",proofRevision,122]],
        ["Program a counter branch","At the same counter value a physical bit can select two different updates. The same comparison returns at arbitrarily late times.",["CompassRadixChoice","select",growthRevision,69]],
        ["A zero test on a signed count","Each unit adds 46 ticks to the arrival time. At nonnegative values the test chooses one of two records to toggle. The next tick uses the written bits. Instructions still come from the starting tape.",["Quad/GliderTallyProgram","Machine.visit",growthRevision,119]],
        ["Two tests with a write between them","Increment B. Compare it with A. This result changes either U or V by one. A fresh comparison of both updated amounts then selects another write. The later repetitions start U and V over.",["WatchHeadCascadeRun","Input.compute",growthRevision,57],"circuits?demo=growth&mode=balances&t=1503"],
        ["A word decides whether to count","A zero test on any finite word enables an unbounded count. Otherwise the counter retains its original value at the chosen precision. Each branch restores the same test word, and the return times can differ.",["CompassPulseCycle","Job.operation",growthRevision,95]],
        ["Zero tests that pass on a result","A control bit toggles a target when an entire field is zero. The result controls the next test in a finite chain while the unread fields stay intact.",["WatchHeadChain","HeadBoundary.execute",growthRevision,34]],
        lab("walltest",6,"Test the initial count with seven fixed cells"),
        lab("unary",268,"A growing word drives a unary counter"),
        lab("policy",125,"All 256 pairs of signed updates and outputs"),
        lab("counterflip",138,"Change the alarm without changing the count"),
        ["A signed count in the reader’s position","Two new packets change duration depending on the current state. Every unit of delay moves the final register 20 sites to the right. The reader can store any signed count across finite inputs.",["Displacement","Weighted.counter",weightedRevision,163],"circuits?demo=weighted"],
        ["A scheduled zero test that feeds another instruction","A fixed clock converts an arbitrarily large delay into a trit. The same continuation appears in both cases. Two following packets take 432 ticks for zero or 444 for positive. Squaring the difference handles either sign.",["ZeroTest","ZeroTest.respond",zeroRevision,109],"circuits?demo=clocks&mode=zero&word=%2B%2B&t=3552"],
        ["An unbounded unary countdown","From a length-dependent starting tick, the clock emits a trit 1 for every unit of a nonnegative signed count, then a trit 0. One orbit covers all these reads with no external updates.",["ZeroTest","ZeroTest.signs",zeroRevision,160],"circuits?demo=clocks&mode=countdown&word=%2B%2B"],
      ]],
      ["Increment, decrement and transfer",[
        ["Division controls the next operation","One cell distinguishes a decrement from an increment and reload after a ternary digit transfer. On the fixed board, the initial ranks eventually join the same sequence.",["CompassTritFixed","decideNext",growthRevision,41],"circuits?demo=growth&mode=tritloop&t=12512"],
        ["A limit on the sweep","Every pair of sweep ranks has a common future. For a fixed computable test of the moving row on one board, eventual acceptance is decidable. This result leaves fixed absolute sites open.",["CompassTritMoving","Panel.moving",growthRevision,57]],
        ["An incoming bit chooses subtraction","A delayed packet chooses whether to subtract one from a word of any width. A moving three-cell test finds the end of the borrow. One independent packet is supplied.",["TransitPostBinary","Ripple.subtract",growthRevision,140]],
        lab("fourpass",1566,"Four subtractions on the same digits"),
        lab("twopass",1272),
        lab("borrow",624,"Subtract one using the digit just written"),
        lab("quarter",180,"Two digits count with a carry"),
        lab("distance",330),
        ["Body and exit instructions on a countdown","Four raw data cells accompany a count. Apply a Toffoli gate at every positive count or once at the exit. After every positive step the next layout is ready with a smaller count.",["ToffoliCountdown","ToffoliCountdown.trajectory",returnRevision,216],"circuits?demo=programs&mode=toffoli&word=B3&t=6144"],
      ]],
      ["Carry propagation and timing",[
        lab("carryscan",16,"Read a carry result at the next visit"),
        lab("speednand",630,"Repeat NAND using the speed of a countdown"),
        lab("rhythm",738,"A rewritten bit changes the next delay"),
        lab("rate",360),
        lab("stagger",300),
        lab("handoff",205,"Feed a count into the next NAND"),
        ["Real data on deep counter taps","A finite patch independently sets data on any chosen finite prefix of the even taps. An update on one group supplies the selector of the next. All depths use the same rule, with a prescribed order of visits.",["TappedPrefix","Flow.memory",growthRevision,108]],
        ["A conditional update at any counter depth","Any four consecutive counter taps encode two two-bit registers. Each time the first is zero the second decrements. The update rule follows the counter’s fixed schedule.",["TappedCPU","Tapped.physical_match",memoryRevision,117],"circuits?demo=storage&mode=scale&t=384"],
        ["Unbounded carries on one fixed background","Flip site 14 on a repeating 20-cell row. Every 384 ticks a new scan starts. It reaches arbitrarily deep digits, each infinitely often. Every digit can affect the next. Their visit order is fixed.",["RulerCarry","Engine.carry",returnRevision,95],"circuits?demo=programs&mode=digits&word=8&t=3072"],
        ["Counters and two moving copies","Clock taps at the left edge give counters of arbitrary precision. Independent readers at opposite edges recover the same finite word at every tick.",["RightDecode","Fanout.recoverRight"],"circuits?demo=copies"],
        ["A recurring loop with data-dependent timing","The phase bit chooses a delay, returns to a trit and re-enters the clock. After one diagnostic cell flip the two delays reverse order and every later aligned read changes.",["ClockLoop","ClockLoop.retention",clockRevision,100],"circuits?demo=clocks&mode=loop&flip=1&t=3852"],
        ["A writable four-phase clock","Two bits select a phase. One instruction tests equality to phase 2, another uses the result in a conditional write. Repeating two fixed packets preserves an editable bit indefinitely.",["ClockFour","ClockFour.retention",clockRevision,133],"circuits?demo=clocks&mode=four&word=2C&t=1764"],
      ]],
    ],
    notes:[
      '<details><summary>Where is the clock break?</summary><p>Read cells −795 through −771 from left to right. The same word <code>0000100101010000010101101</code> is forbidden forever on the perpetual clock. A finite countdown of parameter m agrees with that clock here through tick 1,896m + 11. The word appears at tick 1,896m + 1,440. The observer needs no clock, queue length or computed address.</p><p>The preparation still selects perpetual or finite operation. We need a protocol that lets an unbounded program cause the break on its own run. An alarm for a separately initialized countdown cannot make that decision for it.</p><a class="source" href="https://github.com/skryl/rule30/blob/a8f622c719ed742486e3e12b66df1fcd8373ce26/Rule30/BobbinLogicTailBoundaryPulsePostLive.lean">Read the comparison proof →</a></details>',
      '<details><summary>Can a computed bit start a permanent alarm?</summary><p>Yes. Set three of five input cells low to obtain NOR of the other two. Look for <code>1110110</code> at sites −24 through −18 and a high at site −8, all on the same tick. When both inputs are low, the detector fires every 18 ticks starting at 35 + 36n. Otherwise it stays silent forever.</p><p>The layout chooses the delay n. The computation chooses whether to fire. It still needs a signal generated by the unbounded program.</p><a class="source" href="https://github.com/skryl/rule30/blob/f8e1374679b538f2867e8e6fc165a991f6102ed3/research/general/lamp_stop/BELL_EIGHTEEN.md">Replay the gate and alarm →</a></details>',
      '<details><summary>Can we interrupt a clock that is already running?</summary><p>On a shifted copy of the perpetual clock, site −5 is high at ticks 0, 1,896, 3,792 and every beat thereafter. In a test run, lower that cell on any beat. The 25-cell detector responds 1,488 ticks later. On the untouched run it remains silent.</p><p>This experiment locates a sensitive input. It takes an external edit to drive that input in this test.</p><a class="source" href="https://github.com/skryl/rule30/blob/f8e1374679b538f2867e8e6fc165a991f6102ed3/Rule30/BobbinLogicTailBoundaryPulsePostLate.lean">Check the intervention →</a></details>',
      '<details><summary>What changes at six labels?</summary><p>The worst-case first halt already takes a quadratic number of instructions. We can still calculate a safe bound from the starting counters. Extending an effective deadline to every finite table would decide the two-counter halting problem. The finite deadline method therefore has a limit.</p><a class="source" href="'+home+'/blob/'+counterRevision+'/TWO_COUNTER.md">Two-counter research guide →</a><a class="source" href="'+home+'/blob/'+counterRevision+'/TWO_AFFINE.md">Check a register representation →</a></details>',
      '<details><summary>What does an unbounded counter buy us?</summary><p>The background repeats every 20 cells. Change site 14. At launch 2ⁱ, a new digit appears farther left in the moving frame. The same digit is the nearest mismatch again at every odd multiple of 2ⁱ. A block carrying it controls the next digit. Each launch is 384 ticks after the previous one.</p><p>Other layouts support data-dependent timing and repeated conditional tests. Combining these ingredients into a store a program can modify and revisit remains open.</p>'+proof("Ruler","Ruler.nearest",returnRevision,487)+proof("RulerCarry","Engine.transmits",returnRevision,132)+'<a class="source" href="'+home+'/blob/'+returnRevision+'/RULER.md">Read the construction →</a></details>',
    ],
  },

  {
    id:"memory", name:"Recurrent memory and control", short:"Recurrent memory",
    gap:"Choose and reuse any record",
    summary:"A finite instruction list can shift an unbounded count or use a zero test to write a new value. The live value selects the result. The sequence of instructions comes from the initial row.",
    needs:[
      ["Choose an address", "Use a computed result to reach any earlier record or allocate a new one as storage grows."],
      ["Repeat a full read and write", "Modify the chosen record, restore the controller and read again. Prove that all other records keep their meaning."],
      ["Run a universal machine", "Compile its instructions into the same loop. Show that each instruction finishes and that one local signal identifies exactly the halting runs."],
    ],
    groups:[
      ...currentProofs.memory,
      ["Choosing a record and reusing it",[
        ["A signed sum selects a four-bit record","A nonpositive sum selects a record by its magnitude. Rule 30 computes NOR on two of its bits, flips a third and displays the result. A finite receiver reads two fixed sites 4,946 ticks apart.",["Quad/GliderFetchOrbit","Fetch.readout",proofRevision,59]],
        ["Read a remote pair under repeated control","A pair executes any finite sequence of controlled XORs and holds, restoring adjacent temporary storage. A computed address can select either of two remote cells for later readings.",["TransitSpool","Spool.recurring",proofRevision,42]],
        ["First free slot","Every allocation finds the lowest free address. That address sets the next countdown, and the following scan reads the write. The countdown has no fixed maximum.",["WatchHeadSlotsCycle","Engine.unbounded",growthRevision,59],"circuits?demo=growth&mode=slots&t=141"],
        ["Release a slot and read it again","The next scan reads a freed record and stops there. Every positive slot is freed and filled again without losing the higher records. The occupancy word increases by two each cycle.",["WatchHeadRefundReuse","Machine.immediate",growthRevision,67],"circuits?demo=growth&mode=reclaim&t=141"],
        ["One new bit chooses another bank","A write to one pair determines which member of a second pair changes. All four updated bits return together for another operation.",["ForwardMux","experiment",growthRevision,110]],
        ["A write redirects a later scan","The first output returns as a literal operand three commands later. Comparing two records determines whether to change X or Y. Skipped records keep their values.",["CompassSweepWitness","feedback",growthRevision,44],"circuits?demo=growth&mode=sweepread&t=33312"],
        ["A digit in X directs a write in Y","Each command changes one bit of one unbounded word. At its next visit that new bit controls a write in the other word. The interleaved words form the Gray code of one advancing rank.",["CompassGrayFeedback","Panel.use",growthRevision,107],"circuits?demo=growth&mode=gray&t=224"],
        ["A result addresses the following pair","Every 4,228 ticks a selection supplies the address for the next physical pair while the rest of the program stays intact. Pairs come from a prepared list.",["Quad/GliderTableProgram","Machine.step",growthRevision,79]],
        ["The next address comes from the new value","Every 16 ticks the reader complements the addressed bit of a pair, preserves the other bit and uses the new value to address the next pair. Later passes still repeat earlier choices.",["WatchHeadMuxRun","HeadMux.observe",growthRevision,107]],
        ["A count selects a physical record","Each stored one adds 46 ticks to the trip. An exact match to a requested count routes a write to one record. A mismatch sends it to a nearer one.",["Quad/GliderDelayRun","Delay.running",growthRevision,39]],
        ["A write decides where to write next","Every 512 ticks a choice changes one of two records. On the next sweep that written value selects a target in another pair. A gate also controls the timing of a carry scan.",["WatchHeadPipeCounter","HeadPipe.controlled",growthRevision,69]],
        ["A write selects the next address","A selected bit changes in each new pair. Its new value alone determines which bit to change in the following pair. All older pairs can be read again, in reverse order. Their recorded values stay fixed.",["ForwardStorageSweep","Storage.coupled",growthRevision,76]],
        lab("routed",4096,"Choose a record, read its update and restore both records"),
        lab("twowrites",64,"Use the bit written on the preceding sweep"),
        lab("addressed",1918),
        lab("radial",346),
        lab("switch",12),
        lab("bankroute",6090),
        lab("bankflip",45),
      ]],
      ["Stored answers and resets",[
        ["A gate every 14 ticks","A gate repeatedly combines its own answer with two physical operands. An input 256 cells beyond the first operand changes the answer at visit 95. Earlier data survive in a growing memory.",["PortWriteGateRun","Ready.physical",growthRevision,68],"circuits?demo=growth&mode=threegate&t=1330"],
        ["A Boolean command from two writes","A command controls the second write on a pair. A chosen truth table combines the two writes to control the next pair. Growing sets of old stations repeat the operations together.",["Quad/DuplexLayout","chained",growthRevision,80]],
        ["Both bits survive the reset","One station recovers the skipped value after clearing its register. It uses that value to gate the first selection. The result addresses another pair at arbitrary depth in a prepared tape.",["QuickLibraryPulseDeckReach","Reach.addressed",growthRevision,69],"circuits?demo=growth&mode=deck&t=416"],
        ["A gate result survives a reset","The controller resets three times with three independent inputs. At tick 45 a cell holds the third bit flipped exactly when both other inputs are zero. In one example this result affects the fourth reset.",["MotorTriple","Triple.tested",growthRevision,54]],
        ["A stored choice returns to one site","A NOR of two inputs selects which of two other inputs to read. The two possible sources arrive 855 ticks apart. Both routes put the selected bit at site 29 on tick 3,037.",["Quad/ShuttleCommon","Join.common",growthRevision,57]],
        ["A traveling gate reads its own write","In 33 ticks a marker writes one bit, reads it and carries the result to the next instruction. After the finite program it transmits the final answer indefinitely.",["Quad/GliderReads","Courier.forever",growthRevision,81]],
        lab("writeback",44,"A written bit decides whether the next reset succeeds"),
        lab("shuttle",1459,"A stored decision selects the first writable gate"),
        lab("cascade",78072,"Follow four answers from storage into the next gate"),
        lab("quadpair",18504,"Read two stored bits at five gates"),
        lab("quadrecall",3816,"Recover the first answer after twelve intervening reads"),
        lab("quadlag",14960,"Check forty separate positions beyond the input"),
        lab("vault",1496,"Keep data through a reset of both registers"),
        lab("dualread",5700),
        lab("third",5800),
        lab("drive",5600),
        lab("reload",2900,"Use a saved answer in another write"),
        lab("recall",300,"Recover all 16 gate answers after a clear"),
        ["Two stored bits control a later gate","At every digit of the growing clock, a pair of physical writes supplies a third gate. After any even number of visits, one bit still decides whether changing the other affects the result.",["RulerReturn","Logic.recurrent",storageRevision,121],"circuits?demo=storage&mode=reread&word=3&state=1&t=9221"],
      ]],
      ["Addressable banks and tables",[
        lab("retain",512,"A full bank survives to the next read",0,"A read recovers the address and both data bits of the last write. The low result redirects an overlapping bank and affects the next high write. Another orbit supports retention at arbitrarily many locations."),
        lab("tables",5604,"A table answer addresses memory",0,"The first enabled request selects a bit. This result selects a table entry. The new value can select another table or address an independent memory. A fixed receiver reads the result."),
        ["One bank chooses the next write in another","Each round flips one bit in X. Its new value decides which bit in Y flips on the next round. A separate cell reads the selected value. The six state bits repeat within eight rounds.",["TwoBanksRead","TwoBanks.route",memoryRevision,53],"circuits?demo=storage&mode=banks&t=8192"],
        ["All sixteen gates can steer a write","A two-input gate controls the address bit of a two-cell bank. Only the selected cell changes. A separate output uses exactly the changed value.",["AddressRead","Address.computed",memoryRevision,136],"circuits?demo=storage&mode=address&t=16384"],
        ["A first match selects an array bit","At the first shared 1 the detector receives a marker. An independent data bit from that index reaches a gate. A missing match leaves the detector silent.",["CollisionMemory","Address.lookup",memoryRevision,249],"circuits?demo=storage&mode=match&t=2590"],
        lab("bankpoll",45),
        lab("dual",475,"Two independent selectors per pair",0,"An incoming bit steers the first write. A fresh program bit steers the second. The low output becomes the incoming bit at the next address. A slower clock puts all first results on one row and all second results on the next."),
        lab("twice",43,"One high write supplies two uses",0,"On each preloaded pair, first update the high bit, then use its value to update the low bit. A NAND gate consumes both results to launch another round."),
        lab("wave",65,"A stored value chooses when a write matters",0,"The late result in a pair affects exactly one of two later high writes. The selector picks the early or late visit. Only one bit is changed in the comparison."),
        lab("rotor",8190,"A write steers an overlapping bank",0,"Three banks share eight moving cells. A written bit becomes another bank’s address 6,355 ticks later. Transfers overlap, and at other locations bursts of operations grow arbitrarily long."),
        ["A NOR result redirects the next pair","A NOR gate feeds two command sites. A later gate uses that data to choose which command in another pair changes. The same single-cell seed produces fresh instances every 80 ticks.",["NorDestination","NorHandoff.handoff",memoryRevision,69],"circuits?demo=storage&mode=relay&t=819"],
        ["Alternating NOR destinations","A NOR selector changes one of two commands before both are read. Fresh pairs alternate between the two possible destinations forever.",["NorRouting","NorRouter.routed",memoryRevision,116],"circuits?demo=storage&mode=choice&t=2152"],
        ["Repeated reads from a NOR write","A single 1 on a blank row produces writes that can each affect arbitrarily many later gates. The observer chooses the sample times and addresses.",["NorCause","Schedule.coverage",memoryRevision,108],"circuits?demo=storage&mode=nor&t=4038"],
        ["Returning pairs and simultaneous banks","A pair at sites 0 and 4 is rewritten at tick 5. A marker later controls when the next visit starts. A separate proof finds arbitrarily many such banks active simultaneously on one orbit. The addresses are very far apart.",["Crossing/Addresses","Cycle.simultaneous",storageRevision,89],"circuits?demo=storage&mode=bank&word=10&t=32"],
        ["An address selected inside the orbit","Two raw cells determine a physical selector. It changes the read time by 16 ticks. The result can also be read at a common site and tick for all inputs.",["Crossing/Branch","Branch.fixed",labRevision,118],"circuits?demo=programs&mode=selector&word=01&t=286"],
      ]],
      ["Reading beyond the input",[
        ["A new write changes the next arrival indefinitely","One small initial patch keeps sending a pulse through new records. Both address choices recur, and changing certain writes changes the time of the next contact.",["WatchHeadLiftControl","HeadLift.control",proofRevision,115]],
        ["Send a command to a distant pair","At distant records the receiver selects one member, toggles it, reads the new value into a third cell and restores the pair.",["QuickLibraryCourierReuse","Receiver.readback",growthRevision,103]],
        ["Reload growing registers","A sequence of registers grows in size and location. An answer from a lower register supplies an input to a higher one.",["ForwardRegisterLink","physical",growthRevision,91]],
        ["A growing archive repeats two writes","Every eight ticks a new station receives an earlier write combined with a local mask. At sparse times, unboundedly many old stations can perform two successive writes together.",["Quad/AmpArchive","archive",growthRevision,46]],
        ["Repeat a lookup at every depth","The same reader returns to every finite prefix. A local gate changes a stored bit, uses it and reloads it. The program supplies the order of the addresses.",["QuickLibraryBraidEncoding","complete",growthRevision,102]],
        ["Interleave remote writes and word tests","A written bit passes into the next test or write. Any finite sequence works, with the remaining instructions intact. The program is supplied at initialization.",["Quad/GliderRhythmChain","Machine.append",growthRevision,120]],
        ["A nonlinear gate at arbitrary depth","At the first deviation from a periodic word, two input bits supply a NAND. One tick later the result controls an XOR on a third bit. The gate can recur indefinitely.",["CompassProbe","Compass.gate",growthRevision,19]],
        lab("glider",396,"Pass a computed pulse through arbitrarily many records"),
        lab("rayread",60083,"Read a difference beyond 156 matching cells"),
        lab("ribbon",809,"Use a distant control and recover two saved bits",1),
        lab("remote",3299,"Retrieve two distant records at the same reader"),
        lab("quad",1088),
        lab("front",1990),
        lab("append",7958,"Every old low bit has its own receiver",1,"A finite input and a distinct end marker are followed by fresh records forever. At a checkpoint each low cell controls two later gates. The browser follows nearby records. The proof also gives simultaneous reads with much longer waits."),
        ["A second signal from old records","A later checkpoint keeps every low bit previously written. In a diagnostic copy, invert any subset of them at once. At arbitrarily late checkpoints exactly those receivers change. The receivers occupy prescribed positions.",["RecurrentRereadTrace","Reread.batch",growthRevision,58],"circuits?demo=growth&mode=append&flip=1&t=8374"],
        ["New addresses beyond a finite program","A two-control tape can continue sending a computed pair into fresh positions forever. The new positions receive copies of that pair.",["Crossing/SecondArchive","Dock.archive",growthRevision,102]],
        ["An increasing number of preserved copies","A finite message reappears at arbitrarily many disjoint locations at once. The new copies can count in parallel. Earlier copies return intact at the checkpoints.",["ArchiveMemory","Bank.grow",memoryRevision,86],"circuits?demo=storage&mode=archive&t=68"],
      ]],
      ["Repeated writes and fresh data",[
        ["One write supplies a second register","Two overlapping triples share a physical cell. The first register updates this bit by XOR. On the following visit it controls two lower gates. The dates are chosen in advance.",["TransitPanelMemory","Pair.complete",growthRevision,68]],
        ["Broadcast the next write","A second stored value reaches arbitrarily many later stations. The receivers use it to choose further writes. Their local address sequences have bounded periods.",["ForwardBroadcastWave","source",growthRevision,80]],
        ["Program a growing bank","Three raw bits return at every visit. A program bit sets the direction or enables a toggle, depending on the spacing. The program bit is fixed during these visits.",["ForwardBalance","ForwardBalance.machine",growthRevision,73]],
        ["New records join a working bank","A single 1 on a blank line supplies a growing bank of controllers. Each sweep adds one and revisits all the old ones. A written bit can direct another write within the same controller.",["ForwardWallGrowth","ForwardWall.grows",growthRevision,69]],
        ["An expanding array of recurring gates","Each checkpoint adds a register. The older registers run again and recover their inputs. The latest result helps choose the next operation. Only a finite prefix of the choices can be programmed freely.",["ForwardArray","Bank.machine",growthRevision,16]],
        lab("seam",595,"A computed command controls a neighboring write"),
        lab("contact",17968),
        lab("target",332),
        lab("supply",330),
        lab("mini",140),
        lab("fresh",281,"A first write affects every later choice",2,"A new cell at tick 9 determines which of two targets changes in each later round. On the same orbit, first writes at unboundedly many locations affect recurring gates. Programming successive end writes remains open."),
        lab("couple",468,"New pairs alongside old gates",1,"Every loaded triple computes Z XOR ((NOT X) AND Y). Meanwhile an advancing gate supplies both cells of a new pair. All prior inputs and new pairs can be read together. The new pairs alternate."),
        lab("echo",150,"Either of two complete next inputs",0,"A raw NAND result selects a pair. All four codes for both alternatives are possible. Both bits enter the next gate, though a single independent bit carries the decision between them."),
        lab("fuse",291,"One nonlinear write enables another",0,"Two successive operations compute the Toffoli target p XOR (q AND r) from three earlier writes, for an arbitrary finite array. The earlier controls decide whether the second operation can change the target."),
        lab("sweeps",491,"Three ordered sweeps on one tape",0,"For arbitrary equal-length vectors D, A and B the observed data are D, then D XOR A, then D XOR A XOR B, then D again. The three sweeps repeat. Replacing every first result changes exactly the corresponding second results."),
        ["A single raw change redirects two later writes","Two ordinary visits differ on just one site of the relevant half-line. That new low value selects different destinations. Both resulting data cells differ.",["TappedSingle","Demo.relay",growthRevision,98]],
        ["Two NOR commands read at once","A selector toggles one command. Two gates read the command pair simultaneously. A nonlinear operation and a programmed gate then supply the next selector. Ordinary pairs start at zero.",["NorContinue","NorDual.forever",growthRevision,110]],
        ["A tape of independent pairs","Each written pair chooses the action on the next loaded pair. The proof handles any finite list, one pair every 28 ticks. The pairs are visited once.",["Crossing/BankCarry","Banks.long_link",memoryRevision,97],"circuits?demo=storage&mode=tape&t=56"],
        ["Rereading an edited NAND command","For any finite word, change one command during its use in a diagnostic copy. The next pass reads that change while preserving every other command. The proof allows any finite sequence of these interventions.",["NandRewrite","NandStore.checkpoint",storageRevision,173],"circuits?demo=storage&mode=store&word=11111%2F2&flip=1&t=8198"],
        ["Controlled writes from raw cells","Any finite number of switches can gate a sequence of writes. A separate chain combines an incoming result with a fresh operand. The time bounds grow very rapidly.",["Pulse","Pulse.controlled",labRevision,386],"circuits?demo=programs&mode=pulses&word=11&t=36"],
      ]],
      ["Clocks, latches and repeating gates",[
        ["An infinite sequence of controlled flips","A written XOR result controls the next operation. Every finite input sequence is possible. For any one finite seed and starting launch the incoming bits eventually stay zero.",["TransitLinkLimit","Level.eventually_blank",growthRevision,51]],
        ["The written pair becomes the command","Every four ticks the two latest bits choose whether to keep the next pair, perform a controlled flip or increment. All unread pairs remain available. Passed records are still outside the reader’s reach.",["TransitStreamMachine","Code.machine",growthRevision,47]],
        lab("mxprogram",317,"Program a register with sample, emit and clear"),
        lab("mxloop",246,"A stationary register remembers a positive sample"),
        lab("mxalarm",3233,"Select the first of thirty possible alarm times",1),
        lab("quadops",4352,"Program a stationary gate with eight instructions"),
        lab("sampler",108,"Watch a stationary NOR register sample every 54 ticks"),
        lab("cues",4,"Measure the four waiting times of a stationary NAND"),
        lab("duetgates",9270,"Update two bits on the same clock"),
        lab("duetloop",3310,"Repeat a four-state program forever"),
        lab("duetwatch",16780,"Return one bit to a stationary detector"),
        lab("writegate",6221,"Compute from two writes"),
        lab("write",8855,"Four commands at one site"),
        lab("scanraw",3587,"A bit changes the next read"),
        lab("port",671,"Hand a delayed XOR to a new program"),
        lab("marked",117),
        lab("pace",21,"The result chooses the next instruction time"),
        lab("ripple",1024),
        ["One-bit feedback for unbounded time","Five cells on a repeating left tail select one bit. Every round writes its inverse to the right, reads it back at the original site, and starts another round one cell farther left. A single write intervention changes arbitrarily late samples.",["Loop","Loop.retained",loopRevision,188],"circuits?demo=loop"],
      ]],
      ["Gate chains and control flow",[
        ["A computed bit sets the next gate’s timing","Each of the 16 Boolean functions can combine an incoming result with a fresh data bit. The next instruction receives a one after 668 ticks or a zero after 683 ticks.",["WatchHeadChipInstall","HeadChip.correct",proofRevision,64]],
        ["A nonlinear scan with a new pair at each step","Every finite sequence of one-bit operations occurs. Each physical result becomes a control at the next location. The scan moves one way through the data.",["TransitSweepScript","Sweep.run_script",growthRevision,72]],
        ["Two writable bits per command","Each instruction chooses any of the 256 maps from a pair of bits to a pair of bits. When the supplied commands end, a fixed NAND recurrence takes over.",["Dual","Dual.machine",growthRevision,12]],
        lab("dyadic",1292,"An unlimited chain of controlled flips"),
        lab("compose",140,"Any gate can feed any second gate"),
        lab("travelpair",3807,"Two computed values feed the next NAND forever"),
        lab("outputs",236,"Two inputs, all 256 pairs of answers"),
        lab("frontnor",3893,"A NAND can launch an indefinite NOR chain"),
        lab("tasks",6001),
        lab("select",100),
        lab("twin",1165),
        lab("quick",132,"A transfer within every 17 rounds"),
        lab("gate8",64),
        lab("chain8",31),
        lab("beacon",63,"Select a permanently active clock"),
        lab("schedule",2617),
        lab("dispatch",160,"Two commands per NAND",0,"Each selector toggles one of two independently supplied commands. NAND of that selector and the original left command generates the next selector."),
        ["Two coupled registers and 4,096 instructions","Choose four operations on a two-bit register Y. A second register X counts down and chooses the next operation. An earlier subtraction can affect the carry in a later addition.",["Coupled","CoupledCPU.downstream",memoryRevision,216],"circuits?demo=storage&mode=coupled&t=3072"],
        ["A repeated loop of conditional tests","A finite controller chooses between two polynomial tests. Zero writes 0. Any other result writes 1. A finite-state generator prepares an eventually periodic tape that repeats the complete round. The supplied operands stay fixed.",["BranchLoop","BranchLoop.checkpoint",branchRevision,144],"circuits?demo=programs&mode=branch&word=XH&t=12360"],
        ["An answer selects the following test","The same trit that receives a zero-test result enables one of two delay blocks in the next instruction. An arbitrary finite list can finish with a further packet program.",["Branch","Branch.checkpoint",branchRevision,151],"circuits?demo=programs&mode=choose&word=%2B.&t=74568"],
      ]],
      ["Return paths and delayed signals",[
        ["A speed change reaches a fixed path","A single bit changes the speed of a traveling signal. At the first crossing, a cell rises and participates in the next update. Without the turn the path stays silent.",["Quad/GliderEchoLine","Line.alarm",proofRevision,111]],
        ["A stationary alarm for a first pass","Two independent bits arrive every 240 ticks. The first pair of ones produces the nine-cell signal 000101011 at a fixed station. The input can delay this as long as desired. Reusing the station for generated data remains open.",["WatchHeadFuseAlarm","HeadFuse.stationary",growthRevision,107]],
        ["A receiver for arbitrarily late data","One 32-cell receiver waits across an arbitrarily long gap, signals when the message arrives and computes its complement. Arrival must be aligned to a multiple of 2,048 ticks.",["TransitWestNand","Nand.wait",growthRevision,64]],
        lab("journey",15900,"Send a bit to a distant gate and return it to site 149"),
        lab("lasting",234,"Find a copy and a complement in every twelve samples"),
        lab("outpost",274,"A NAND outside the original register"),
        lab("far",330),
        lab("remotegate",275),
        lab("returnline",248),
        lab("timed",339),
        lab("fork",44,"A selector chooses the direction of travel",1,"The NAND of four input cells selects a left or right branch. Both leave the same next controller ready to use the complemented result. The compact program alternates."),
        lab("trip",120,"A bit returns to the launch site",0,"One signal travels both ways. After returning, it continues to a fixed sixteen-cell detector. The input 1 causes exact period-17 reports, and 0 causes permanent silence."),
        lab("marker",13500,"One distant site can turn a signal",0,"The first cleared switch among arbitrarily distant locations creates a moving marker and turns the carrier. With no switches set, that marker never appears. Switch positions are chosen at initialization."),
        lab("capture",19266,"Generated pairs reach a stationary detector",1,"For up to four generated pairs a physical register records whether an exact target occurred. A receiver converts this answer to an alarm or permanent silence. The read time is fixed in advance."),
        ["Round trips can run in a cycle","A finite schedule of trips can repeat, using the returning bit at each new launch. A separate version ends a finite list at a stationary detector. The detector version does not yet wait for an unknown decision.",["ReflectAlarm","ReflectAlarm.accepts",growthRevision,164]],
        ["Overlapping signals between two registers","A gate issues a bit every 52 ticks. Each bit travels for 1,293 ticks before meeting a stored value. The receiver XORs the pair and uses the result as its next stored value.",["RecurrentFlow","Far.every",memoryRevision,16],"circuits?demo=storage&mode=flow&t=4482"],
        ["Two input strings launch a signal","The first position containing two ones determines exactly when a stationary detector fires. Neither input can launch it alone.",["CollisionChain","Chain.first_tick",memoryRevision,552],"circuits?demo=storage&mode=collision&t=996"],
        ["A physical handoff between registers","An inverted bit passes into a second register. A recurring marker holds the OR of two independent input sites. Its value feeds the next gate.",["Crossing/Readout","Transfer.physical",memoryRevision,27],"circuits?demo=storage&mode=send&t=31"],
        ["Two linked gates with a returning program","In a 48-cell layout, any two binary gates on the specified wiring execute every 2,048 ticks. A gate can read the previous round’s write. Four rounds restore all the bits.",["Programmable","Programmable.paired",returnRevision,345],"circuits?demo=programs&mode=paired&word=88&state=24&t=4096"],
        ["Repetition of any three-input gate","Five register cells followed by 43 program cells apply any of 256 gates. The output toggles one bit. The controls and program return at every checkpoint.",["Programmable","Programmable.code_ok",returnRevision,331],"circuits?demo=programs&mode=single&word=E8&state=24&t=2048"],
        ["A computed bit controls each successive read","Choose a receiver after three or four writes. Its output controls the next encounter forever. Flipping only one result reverses the next physical sample 78 ticks later.",["Crossing/Infinite","Connect.causal",returnRevision,116],"circuits?demo=programs&mode=chain&word=01&t=157"],
        ["A return path before every gate","Copy a bit, write its complement one site to the right, then read it back. The returned bit enters a multiplexer. An intervention on any of the three sites substitutes a different operand while preserving the unread program.",["Forward","Forward.program",returnRevision,216],"circuits?demo=programs&mode=forward&flip=1&t=624"],
        ["A delayed NAND link","A NAND output travels an adjustable distance before another NAND uses it. The proof allows any number of 221-tick delays.",["NandLink","NandLink.delayed",returnRevision,228]],
        ["Three rotations of a feedback queue","With a two- or three-bit queue, the same fixed sites show every update on one orbit. A four-bit queue uses an XOR of two sites per bit. Switching a written cell in a diagnostic copy changes the returning bit and a later write. All three templates fail on an extra update for at least one input.",["FixedQueue","FixedQueue.three_orbit",queueRevision,264],"feedback"],
      ]],
    ],
    notes:[
      '<details><summary>Which write depends on the last one?</summary><p>Start the two banks at zero. After 4,096 ticks X0 has become 1 and Y0 is 1. That new X0 directs the second write to Y1. Try Flip one cell. Changing X0 alone redirects the write to Y0. Both Y bits now differ between the runs.</p><p>The ordinary circuit needs no edits. It revisits the same registers every round, but all six state bits repeat. Another circuit preserves the address and both data bits between visits. Try <a href="#circuits?demo=growth&mode=retain&t=512">the returning pair</a>. The growing tape still needs a controller that can choose any old record.</p>'+proof("TwoBanksRead","TwoBanks.persistent",memoryRevision,118)+'<a class="source" href="#circuits?demo=storage&mode=banks&t=8192">Trace two writes →</a><a class="source" href="#circuits?demo=storage&mode=tape&t=56">Follow a tape →</a></details>',
      '<details><summary>Lean verified · an indefinitely repeating bit</summary><p>A five-cell patch selects either R or D according to C and loads the result after six ticks. A moving loop then inverts it every three ticks. Changing a single physical write in a diagnostic copy changes arbitrarily late samples. The loop keeps one bit. It has no mechanism for growing a queue.</p>'+proof("Loop","Loop.selector",loopRevision,259)+proof("Loop","Ready.retain_write",loopRevision,275)+'<a class="source" href="#circuits?demo=loop">Follow the bit →</a></details>',
      '<details><summary>Lean verified · bounded feedback</summary><p>Write NAND of a register bit and the queue head to the tail. Keep the head as the next register. A shared template for each size works on all inputs through 6, 9 or 12 updates. The four-bit version uses an XOR reader. The examples use initial constants fitted to a fixed horizon, and each fails on the next all-zero-input checkpoint.</p>'+proof("FixedQueue","FixedQueue.causal_two",queueRevision,277)+proof("FixedQueue","FixedQueue.four_orbit",queueRevision,325)+'<a class="source" href="#circuits">Try a diagnostic flip →</a><a class="source" href="'+home+'/blob/'+queueRevision+'/FEEDBACK.md">Read the experiments →</a></details>',
      '<details><summary>Lean verified · why change the queue?</summary><p>Even an indefinitely working NAND queue of n bits would settle onto a cycle whose period divides 2n + 1. Longer queues alone cannot supply the control we need. Other results constrain small detectors, fast edge readers and exact arrays of tiles.</p>'+proof("QueuePeriod","QueuePeriod.spectrum",boundsRevision,399)+'<a class="source" href="'+home+'/blob/'+boundsRevision+'/BOUNDS.md">Four design limits →</a></details>',
    ],
  },

  {
    id:"words", name:"Growing word machines", short:"Growing words",
    gap:"Control every rewrite",
    summary:"A fixed rule can grow a word, change its length and recover stored data. The external reader uses a growing physical width to choose a test. A different goal is to make the word itself choose and carry out each rewrite, with a fixed site reporting the first terminal turn.",
    needs:[
      ["Encode instructions and data", "Give the growing word a program representation that supports the branches of a known universal model."],
      ["Preserve the representation", "Prove that each rewrite or reset keeps the unread data intact and reaches the next instruction in finite time."],
      ["Use the turn as a halt", "Show that the fixed detector fires exactly on source halts, with no limit on the number of rewrites before a turn."],
    ],
    groups:[
      ...currentProofs.words,
      ["Growth, rewriting and readback",[
        ["A distant choice of three widths","Two inputs at arbitrary depth can keep the width, shorten by one or shorten by two. A fixed site reads the first input through the time of its first pulse.",["TideChoice","choice",growthRevision,60],"circuits?demo=growth&mode=tide&t=67"],
        ["Shorten and grow indefinitely","Every 172 ticks contain a high NOR output that shortens a word. Its width eventually stays above any chosen limit. Programming successive remote choices remains open.",["TideNor","deep",growthRevision,100],"circuits?demo=growth&mode=tide&t=88"],
        ["Recover any width with one moving cell","For m digits the same receiver works for all words. Its 2ᵐ changes identify the word by an external lookup. A neighboring cell also exchanges two bits on every visit.",["RayListenPhase","readsAt",growthRevision,96],"circuits?demo=growth&mode=listen&t=12"],
        ["A selector and a growing word","Every 368 ticks the previous answer selects site 17 or 18. The two routes meet at site 15. All past words have a decoder, but the processor itself only reads the newest record.",["Quad/FunnelMemory","Memory.archive",growthRevision,168]],
        lab("compass",2690,"A reset count changes a later XOR"),
        lab("storecmd",600,"Recover a completed instruction history",1),
        lab("sensor",5228,"Read a changing word and return the decision",1,"Every 373 ticks a control circuit resamples seven sites. The outcome selects a branch, reaches a gate and travels back. A fixed 381-site detector reports every positive result with no false matches."),
        lab("grow",41,"The entire row encodes a longer word",0,"Load any word in base four. Each scan rewrites every digit and adds four. Every seventh tick the whole row is the same compiler’s encoding of the new word, translated. The scan has one fixed update rule."),
        lab("edge",22,"The growing edge carries a computed answer",1,"All 16 gates have layouts with the same two input sites. Their answer chooses one of two four-digit blocks. A single change at any report reverses every later report. The decision stays fixed on an ordinary run."),
        ["A nonlinear trigger for growth","Two inputs can start a signal whose representation doubles in width at arbitrarily late stages. Its growth alone supplies no programmable queue.",["GrowingGate","GrowingGate.growing",labRevision,215]],
        ["Distinguishable carry histories","Different carry histories from equal-length programs can be told apart by appending the same suffix and reading two adjacent cells. The suffix may depend on the programs.",["Sections","Sections.distinguish",labRevision,284]],
      ]],
      ["Stationary alarms and their limits",[
        ["One remote bit decides a stationary alarm","A single distant cell selects a return to site zero or permanent silence. A short instruction can reverse these two outcomes.",["MotorLanding","Landing.complete",proofRevision,44]],
        ["A continuous test at one cell","Site 0 sees a 1, a 0 and nine arbitrary bits followed by another 0 exactly when a growing word turns its controller back. Two inputs differing at site 183 give a first signal at tick 485 and silence forever.",["QuickLibrarySteerHeard","Signal.exactSignal",growthRevision,55],"circuits?demo=growth&mode=stopcell&t=485"],
        ["A growing word sends its reader back","Every 11 ticks a reader tests seven bits, rewrites the word and advances or turns. A change 113 bits into the input can reverse the nineteenth decision. A fixed pair of sites detects the return.",["QuickLibrarySteerEncode","Motor.encoded_iff",growthRevision,58]],
        ["A growing word with a decidable stop test","Keep the prescribed left background fixed and choose any right half. The first 01 at sites 0 and 1 arrives before 4 × 123⁸⁷ ticks or never arrives. No program in the right half alone can make this test recognize universal halting.",["WatchBound","Bound.deadline",growthRevision,22],"circuits?demo=growth&mode=watch&word=3D2ADB09EC1BBB89D93264C993264C993264C99&t=604"],
        lab("watch",240,"A continuous stop test on a growing word",3,"Two fixed sites show 01 exactly four ticks after a live pass finds 4, 8 or C as the lowest digit. The entire word is rewritten between tests. The example runs for 240 ticks. A diagnostic change at one fresh site makes the detector stay silent forever."),
        ["One more block prevents every report","The same data follows a row of seven-cell blocks. Twelve blocks give a first hit at tick 580. Every count from thirteen onward gives permanent silence.",["WatchWitness","Witness.threshold",growthRevision,54],"circuits?demo=growth&mode=watch&word=7A55B613D8377713B264C993264C993264C99&t=580"],
        ["A moving marker turns or escapes","The same marker can travel in either direction. A control bit determines whether it returns to the detector after an arbitrarily long trip or escapes forever.",["QuickLibrarySteerTurn","Turn.detector",growthRevision,190]],
        lab("watchgate",52,"Every gate can produce an exact alarm",0,"Two input sites on the growing word control the first 01. Every true answer reports at tick 52. Every false answer enters a set that can never report, for any higher data."),
      ]],
      ["Looking up data after a write",[
        ["A stored address selects the answer","Two input bits compute an address. Eight returns later the address and both records still occupy separate cells. The chosen bit determines whether site zero reports.",["MotorRoute","Route.autonomous",proofRevision,37]],
        ["A controller searches three records","The first pair other than 00 determines the result. On 01 or 10 a signal reaches site zero. On 11 even a later match cannot produce a report.",["MotorSearch","Search.first_failure",proofRevision,52]],
        ["A table lookup at a computed address","A physical reader picks one bit from each pair. Its high choices determine the address in a separate table. Thirteen ticks after the first contact word at sites 0 to 9, site 0 reports the selected entry.",["QuickLibraryLookup","Lookup.complete",growthRevision,39]],
        ["Two stored writes open a growing scan","The NOR of two freshly written bits alternates between blocking and allowing access to records at unbounded distances. The order of the visits follows a counter.",["QuickLibraryRankStartRun","ticket",growthRevision,101]],
        ["The same probe reads twice","A stationary 52-tick probe reads two literal data cells at different distances. The earlier result can suppress the second value. This is proved for specific placements.",["QuickLibraryPulseLoopSelect","Loop.first_report",growthRevision,105]],
        ["A stationary controller uses its next write","Every 33 ticks a computed bit selects a response from the growing word. The answer feeds a new write. A fixed twelve-cell pattern reports a hit at any time. The three commands repeat in a fixed order.",["QuickLibraryPulseCycle","Cycle.physical",growthRevision,69]],
      ]],
    ],
    notes:[
    ],
  },

  {
    id:"arithmetic", name:"Arithmetic search", short:"Arithmetic search",
    gap:"Generate candidates on the row",
    summary:"Rule 30 can evaluate a polynomial on a proposed tuple and signal a zero. In the current-row experiment an external calculation enumerates candidate deletion histories, and physical cells test the candidate against the input. The polynomial route still needs successive guesses on a single orbit.",
    needs:[
      ["Generate every candidate", "Encode the input once. Enumerate all tuples of natural numbers on the same run, with enough storage for arbitrarily large values."],
      ["Repeat the equation test", "Evaluate the same polynomial on each tuple. After a failed test, keep the input, advance the search and reset the evaluator."],
      ["Prove exact detection", "Trigger a local signal precisely on a zero. Use a polynomial representing a universal halting set to prove both directions."],
    ],
    groups:[
      ...currentProofs.arithmetic,
      ["Polynomial evaluation and zero tests",[
        ["From a polynomial representation to a Rule 30 test","Assuming a polynomial represents the target set, membership is equivalent to a successful test on some witness tuple. Each tuple still requires its own initial row.",["Diophantine","Diophantine.reduction",proofRevision,88]],
        ["A signed sum sets a stationary alarm","At site −54 a fixed 13-tick word appears exactly when the total of a finite program of signed operations is nonpositive.",["Quad/GliderThresholdProgram","Threshold.verdict",proofRevision,99]],
        ["A single cell reports a branch result","At site 1 the eight readings 01000010 occur exactly when the arithmetic program returns one. The word then repeats every 17 ticks.",["Quad/GliderLampSignal","Lamp.temporal",proofRevision,80]],
        lab("balance",18873,"A permanent alarm for polynomial evaluation",0,"The same eight sites report zero or nonzero for any compiled integer polynomial on a supplied tuple. Exactly one answer recurs, every 17 ticks. Each new assignment still needs an initial encoding."),
        ["An arithmetic control at every digit","A finite encoding of a polynomial and its operands gives a recurring zero-test flag. That flag participates in a physical two-input operation at each digit. Each invocation starts with the same encoded operands.",["ArithmeticRuler","Arithmetic.writes",storageRevision,120]],
        ["Polynomial arithmetic at the origin","Signed words stand for integers. Concatenation adds delays. Replacing a unit block by a second expression multiplies them. Squaring gives a nonnegative delay. Site 0 at a scheduled tick is low exactly for a zero result.",["Polynomial","Polynomial.decide_zero",polynomialRevision,228],"circuits?demo=programs&mode=product&word=%2B--&t=294564"],
        ["Equality from one physical cell","Given a word of pluses, minuses and dots, a quadratic-size arrangement of packets makes the final displacement proportional to the square of the count difference. Site 14 is zero at a scheduled tick exactly when the counts match.",["Square","Square.counts",weightedRevision,231],"circuits?demo=weighted&mode=square&word=%2B%2B--"],
      ]],
      ["Addition and addressing by a count",[
        ["An adder for every width","For any bit width, a scan returns the sum of two words with an incoming carry. The digit beyond the sum gives the outgoing carry.",["RingAddition","Add.addition",proofRevision,61]],
        lab("adder",23878),
        ["A computed count addresses an array","Count positions where two vectors both have a 1. The elapsed time routes the corresponding bit from a separate array to a fixed reader. The next update inverts the bit.",["CollisionDot","Dot.lookup",memoryRevision,76],"circuits?demo=storage&mode=dot&t=53146"],
        ["An exact signed counter","Encode a positive or negative integer in a finite patch. Every 384 ticks in the moving frame the whole row encodes the next integer. No register width is needed in the initial row.",["PhaseMemory","Memory.moves",storageRevision,214],"circuits?demo=storage&mode=signed&word=-3&t=1152"],
        ["Addition to a register of any chosen width","Supply a signed count with nonnegative total. A register of n bits advances once per unit of the count. At the first zero flag the phase gives the sum modulo 2ⁿ.",["Accumulator","Accumulator.transfer",addRevision,224],"circuits?demo=programs&mode=add&word=%2B%2B&state=7&t=31524"],
      ]],
    ],
    notes:[
      '<details><summary>What does the polynomial reduction establish?</summary><p>For a given polynomial and tuple of natural numbers, site 0 verifies a zero at a computable time. The external Davis–Putnam–Robinson–Matiyasevich theorem represents each computably enumerable set by such an equation with unknown witnesses. Given that representation, Lean reduces membership to whether some witness tuple passes the test.</p><p>Different guesses give different initial rows. Searching those guesses in one autonomous run remains open.</p>'+proof("Diophantine","Diophantine.reduction",polynomialRevision,88)+'<a class="source" href="'+home+'/blob/'+polynomialRevision+'/POLYNOMIALS.md">Proof and references →</a></details>',
    ],
  },

  {
    id:"misc", name:"Misc", short:"Misc",
    gap:"Proof tools and limits",
    summary:"These results test what a detector can infer from one column, a moving path or a short word. The assumptions matter. A lower bound for one encoding or sampling schedule can leave other readers possible.",
    groups:[
      ...currentProofs.misc,
      ["Rule 30 and limits on detection",[
        ["A sufficient condition for a fixed detector","Given a simulation invariant, finite progress and a correct local detector, the detector reports exactly when the source halts. The theorem is conditional on constructing such a simulation.",["Simulation","Simulation.correct",proofRevision,71]],
        ["A sufficient condition for a freely located word","If every simulated pass preserves the tape encoding and produces a designated word exactly on marked passes, eventual detection is equivalent to reaching the mark. A concrete universal instance is still missing.",["Cook","Cook.pass",proofRevision,110]],
        ["Exact Rule 30 evolution","A finite patch between two periodic tails defines an entire integer line. Each finite observation needs only its backward light cone.",["Locality","light_cone",revision,7]],
        ["Exclude specific dead ends","The alarms 0, 1 and 11 are decidable on all periodic tails. An alternating left tail also admits a fixed-window decision procedure. A separate theorem rules out a five-cell pilot header with distinct 1–6 cell blocks, left period at most four and a detector inside the header.",["Plan/Probe","Probe.correct"]],
        ["A sharp limit on four adjacent cells","All 4,096 four-cell maps in the zero-residue class admit recurring 64-tick programs. At least one requires the full 64 ticks. Two spacers expand the library to 32,768 four-bit maps.",["TransitReturnMinimum","Library.optimal",growthRevision,45]],
        lab("transit",1685),
      ]],
      ["Boolean and reversible logic",[
        lab("fourkey",512,"Program 32,768 reversible four-bit operations"),
        lab("gatepair",11489,"All 256 ordered pairs of Boolean gates"),
        lab("scanner",29927,"Choose any twelve outputs"),
        ["An indefinitely recurring formula answer","The seven-state compiler evaluates a finite Boolean formula from input copies, their complements and constants. The answer reappears 49 sites farther left every 112 ticks. The number of preparation steps depends on the formula.",["SevenFormula","Circuit.physical",storageRevision,125],"circuits?demo=storage&mode=seven&word=11&t=6720"],
        ["All 8,192 four-cell actions","A fixed 26-cell clock realizes every action possible on a four-cell moving register with arbitrary boundary signals. The action sequence is chosen by the observer’s read times. The program cannot choose those times for itself.",["ActionTiming","Actions.next",storageRevision,351],"circuits?demo=storage&mode=actions&state=5&t=271666"],
        ["Restoring temporary bits under external control","If an external source can freely choose both boundary bits at every tick, an arbitrary finite Boolean formula can toggle a target and restore the other bits, including temporary storage. Realizing the required boundary autonomously is an open step.",["Controlled","Formula.computes",storageRevision,460]],
        ["Any finite Boolean formula","A compiler turns variables, AND and NOT into five-state instructions. Each initial site is a constant or a raw copy of one input. A single physical cell reports the answer. The waits in the full proof grow as a tower of powers of two. The demo shows one switch.",["FiveFormula","Formula.physical",returnRevision,193],"circuits?demo=programs&mode=five&word=B&t=1028"],
        ["Sixteen gates on every tile","Each 232-cell tile takes its own pair of inputs. All sixteen binary outputs are simultaneously visible at tick 6. They recur every 17 ticks.",["ClockTiles","ClockTiles.parallel",returnRevision,116],"circuits?demo=programs&mode=tiles&word=7&t=6"],
        ["Three raw inputs and 192 permutations","Three independent sites load a negative-control Toffoli. Two commands compose on the resulting register and generate exactly 192 permutations.",["RoutingLoad","Triple.execute",labRevision,108],"circuits?demo=programs&mode=router&word=010&t=49"],
        ["All 65,536 four-input truth tables","Four input sites vary in a fixed 16-cell patch. Choose a tap and phase to read any Boolean function of them every 16 ticks. The observer selects the function.",["Lookup","Lookup.lookup",labRevision,114],"circuits?demo=programs&mode=lookup&word=6996&state=7&t=551890"],
        ["All 16 Boolean instructions","The compiler prepares any finite program independently of its two data bits. After every instruction, all eight data cells encode the correct new pair.",["Register","Register.computer"],"simulator?op=7"],
        ["Operand loading and persistent readout","A NAND chain consumes fresh encoded operands and transfers the answer to a signal that can be read indefinitely.",["Nand","Nand.output"],"circuits?demo=nand"],
        ["A recurring three-input gate","Three independently set input cells load an encoded Toffoli gate. Every four ticks the target flips if both controls are 1. The controls stay fixed. A separate startup pattern computes the sum and carry of a half-adder.",["MovingCounter","MovingCounter.Toffoli.readout",movingRevision,817],"circuits?demo=moving&mode=toffoli&bits=110&t=12"],
        ["Five hidden bits and sixteen simultaneous gates","Nearby cells retain the last five inputs while the original register stays at 1. All two-input gates appear ten ticks later. Two results feed later gates on the same orbit. An external decoder can recover the whole history from a growing block.",["Wake","Wake.every_clock",wakeRevision,276],"circuits?demo=wake&bits=1101&k=2&t=1102"],
        ["Two moving bits and eight reversible effects","One command decrements a two-bit number. The other flips the high bit when the low bit is zero. A compiler encodes arbitrary mixtures using six cells per command. The registers move two sites left every four ticks.",["MovingCounter","MovingCounter.program_result",movingRevision,368],"circuits?demo=moving&mode=program"],
      ]],
      ["Finite control and information transfer",[
        lab("dfa",18390,"Recognize a pattern with a four-state automaton"),
        lab("live",1950,"All 256 maps of a two-bit state",1),
        lab("boundary",314,"A programmable boundary",1,"A command lets the current register choose between two raw fields. Its answer moves the last nonperiodic digit by 224, 228 or 232 digits. The consumed prefix retains the past commands."),
        ["An alarm for a three-state program","An eight-cell detector stays quiet during the program. After acceptance it rings every 17 ticks forever. Rejection keeps it silent at every tick.",["TritProgram","TritLatch.automatic",memoryRevision,104],"circuits?demo=storage&mode=alarm&t=885"],
        ["Eight cells visit sixteen states","A control bit starts a four-step sequence. A write in one step changes two sites in the next. All sixteen data states return in 32 ticks.",["Sequencer","Sequencer.reread",memoryRevision,192],"circuits?demo=storage&mode=sequence&t=4"],
        ["Transport of arbitrary binary messages","A fixed nine-cell detector reads bits and blanks every 48 ticks. The proof covers every unread symbol and every intervening tick.",["WireEncoding","Wire.tape"],"circuits?demo=wire"],
        ["Any three-state automaton","A register holding 0, 1 or 2 reads command packets. Two swaps and one merge implement all 27 possible transitions in at most five commands each. This program works on every starting state and the remaining stream stays intact.",["PacketPrograms","Trit.automaton",packetRevision,275],"circuits?demo=packets&machine=trit"],
        ["A clock bit enters a NAND gate","A four-cell clock changes every 12 ticks. When the packet reader arrives, a physical NAND combines count parity and the test for trit 2. A moving marker identifies the output sample.",["PhaseGate","PhaseGate.gate",phaseRevision,422],"circuits?demo=weighted&mode=phase&word=NAB&state=1&t=660"],
      ]],
    ],
    notes:[
      '<details><summary>How can any formula run on five states?</summary><p>A command has three versions. Two differ in one cell. That single cell can be an input bit. A compiler combines these switches using Barrington’s width-five construction. If a formula is false, the combined action does nothing. If true, it rotates the five states. One output cell gives the answer.</p><p>The formula fixes the layout and the time. The waits needed to protect earlier blocks get extremely large. This proves a finite computation for each formula. A universal machine must support unbounded runs from a single encoding.</p>'+proof("FiveFormula","Formula.physical",returnRevision,193)+'<a class="source" href="#circuits?demo=programs&mode=five">Try the physical switch →</a></details>',
      '<details><summary>Separate question · can the center eventually repeat?</summary><p>Start with one black cell and watch its original position. Any repeating block of length at least 24 × 3ᵏ would need at least k + 3 zeros. Fixing an upper limit on the number of either symbol also bounds the period length. The proof covers every possible starting time. Fifty specific repeating words and their rotations are excluded. Even eventual alternation remains open here.</p>'+proof("CenterZeros","Center.center_zeros",storageRevision,159)+proof("CenterHigh","Center.center_high_weight_bound",storageRevision,285)+'<a class="source" href="'+home+'/blob/'+storageRevision+'/CENTER.md">Read the center-column results →</a></details>',
      '<details><summary>Lean verified · 28 register transformations</summary><p>Every program has the same effect on the final pair as a list of at most two instructions. There are exactly 28 such effects. For each block T, applying it six times gives the same final state as applying it twice. So a fixed instruction block for each occurrence of one letter and a test on the final pair cannot recognize lengths divisible by three. This restriction concerns the register only. The intermediate transcript can be much longer.</p>'+proof("RegisterPower","Power.normal",programRevision,60)+proof("RegisterPower","Power.no_mod_three",programRevision,88)+'</details>',
      '<details><summary>Lean verified · the 56-bit message</summary><p>The physical B samples on the same Rule 30 orbit spell RULE 30 in seven bytes. The final sample is at site −308 on tick 316. The recording shows every tick from the browser simulator.</p>'+proof("Print","Serial.message",programRevision,56)+'<a class="source" href="./rule30-demo.mp4">Watch the replay →</a><a class="source" href="./rule30-computer.pdf">Programming Rule 30 (PDF) →</a></details>',
      '<details><summary>Lean verified · both moving edges together</summary><p>On periodic backgrounds, any finite-state observer of both outward-moving half-lines must eventually repeat. This includes a reader carrying a finite clock. The slower loop travels inside the expanding interval between those two edges.</p>'+proof("Edges","Edges.hit_iff",loopRevision,167)+'</details>',
      '<details><summary>Computational evidence · finding the instruction set</summary><p>A breadth-first search visited 7,360 joint states for the four initial inputs and found 36 actions that restore valid data words. We selected one implementation for each truth table. Lean independently verifies those 16 choices. The search counts are experimental.</p><a class="source" href="'+home+'/blob/'+revision+'/results/register.json">Search record →</a></details>',
      '<details><summary>Conditional theorem · what remains to be proved</summary><p>Fix a universal machine U. Find two fixed periodic tails and an effective encoder E placing a finite patch between them. For every input y, U(y) must halt exactly when a fixed pattern appears at a fixed interval at some tick of Rule 30 on E(y).</p><p>Lean already derives this kind of equivalence for a source program once a concrete construction satisfies its hypotheses. The missing part is a Rule 30 instance with an effective decoder, clock and invariant.</p>'+proof("Plan/Pass","Construction.correct")+'</details>',
    ],
  },
];
