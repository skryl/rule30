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
const home="https://github.com/skryl/rule30";
const lines={
  "Register.computer":165,"Register.table":112,"Commands.restore":66,"Commands.scan":280,
  "Nand.checkpoint":69,"Nand.output":118,"Nand.load_spec":13,"Gate.nand":166,"Word.gate":31,
  "Wire.tape":86,"Counter.clock":45,"Fanout.recoverLeft":244,"Fanout.recoverRight":59,
  "Target.reach_iff":175,"Construction.correct":269,"Probe.correct":75,"Header.no_construction":194,
};
export function proof(file,name,rev=revision,line=lines[name]) {
  return '<a class="source" href="'+home+'/blob/'+rev+'/Rule30/'+file+'.lean'+(line?"#L"+line:"")+'">'+name+' →</a>';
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

const milestones=[
  ["Exact Rule 30 evolution","A finite patch between two periodic tails defines an entire integer line. Each finite observation needs only its backward light cone.",["Locality","light_cone"]],
  ["All 16 Boolean instructions","The compiler prepares any finite program independently of its two data bits. After every instruction, all eight data cells encode the correct new pair.",["Register","Register.computer"],"instructions"],
  ["Operand loading and persistent readout","A NAND chain consumes fresh encoded operands and transfers the answer to a signal that can be read indefinitely.",["Nand","Nand.output"],"experiments?demo=nand"],
  ["Transport of arbitrary binary messages","A fixed nine-cell detector reads bits and blanks every 48 ticks. The proof covers every unread symbol and every intervening tick.",["WireEncoding","Wire.tape"],"experiments?demo=wire"],
  ["Counters and two moving copies","Clock taps at the left edge give counters of arbitrary precision. Independent readers at opposite edges recover the same finite word at every tick.",["RightDecode","Fanout.recoverRight"],"experiments?demo=copies"],
  ["One-bit feedback for unbounded time","Five cells on a repeating left tail select one bit. Every round writes its inverse to the right, reads it back at the original site, and starts another round one cell farther left. A single write intervention changes arbitrarily late samples.",["Loop","Loop.retained",loopRevision,188],"feedback?demo=loop"],
  ["Two moving bits and eight reversible effects","One command decrements a two-bit number. The other flips the high bit when the low bit is zero. A compiler encodes arbitrary mixtures using six cells per command. The registers move two sites left every four ticks.",["MovingCounter","MovingCounter.program_result",movingRevision,368],"feedback?demo=moving&mode=program"],
  ["A recurring three-input gate","Three independently set input cells load an encoded Toffoli gate. Every four ticks the target flips if both controls are 1. The controls stay fixed. A separate startup pattern computes the sum and carry of a half-adder.",["MovingCounter","MovingCounter.Toffoli.readout",movingRevision,817],"feedback?demo=moving&mode=toffoli&bits=110&t=12"],
  ["Any three-state automaton","A register holding 0, 1 or 2 reads command packets. Two swaps and one merge implement all 27 possible transitions in at most five commands each. This program works on every starting state and the remaining stream stays intact.",["PacketPrograms","Trit.automaton",packetRevision,275],"feedback?demo=packets&machine=trit"],
  ["A signed count in the reader’s position","Two new packets change duration depending on the current state. Every unit of delay moves the final register 20 sites to the right. The reader can store any signed count across finite inputs.",["Displacement","Weighted.counter",weightedRevision,163],"feedback?demo=weighted"],
  ["Equality from one physical cell","Given a word of pluses, minuses and dots, a quadratic-size arrangement of packets makes the final displacement proportional to the square of the count difference. Site 14 is zero at a scheduled tick exactly when the counts match.",["Square","Square.counts",weightedRevision,231],"feedback?demo=weighted&mode=square&word=%2B%2B--"],
  ["A clock bit enters a NAND gate","A four-cell clock changes every 12 ticks. When the packet reader arrives, a physical NAND combines count parity and the test for trit 2. A moving marker identifies the output sample.",["PhaseGate","PhaseGate.gate",phaseRevision,422],"feedback?demo=weighted&mode=phase&word=NAB&state=1&t=660"],
  ["Five hidden bits and sixteen simultaneous gates","Nearby cells retain the last five inputs while the original register stays at 1. All two-input gates appear ten ticks later. Two results feed later gates on the same orbit. An external decoder can recover the whole history from a growing block.",["Wake","Wake.every_clock",wakeRevision,276],"feedback?demo=wake&bits=1101&k=2&t=1102"],
  ["A recurring loop with data-dependent timing","The phase bit chooses a delay, returns to a trit and re-enters the clock. After one diagnostic cell flip the two delays reverse order and every later aligned read changes.",["ClockLoop","ClockLoop.retention",clockRevision,100],"feedback?demo=clocks&mode=loop&flip=1&t=3852"],
  ["A writable four-phase clock","Two bits select a phase. One instruction tests equality to phase 2, another uses the result in a conditional write. Repeating two fixed packets preserves an editable bit indefinitely.",["ClockFour","ClockFour.retention",clockRevision,133],"feedback?demo=clocks&mode=four&word=2C&t=1764"],
  ["A scheduled zero test that feeds another instruction","A fixed clock converts an arbitrarily large delay into a trit. The same continuation appears in both cases. Two following packets take 432 ticks for zero or 444 for positive. Squaring the difference handles either sign.",["ZeroTest","ZeroTest.respond",zeroRevision,109],"feedback?demo=clocks&mode=zero&word=%2B%2B&t=3552"],
  ["An unbounded unary countdown","From a length-dependent starting tick, the clock emits a trit 1 for every unit of a nonnegative signed count, then a trit 0. One orbit covers all these reads with no external updates.",["ZeroTest","ZeroTest.signs",zeroRevision,160],"feedback?demo=clocks&mode=countdown&word=%2B%2B"],
  ["Three rotations of a feedback queue","With a two- or three-bit queue, the same fixed sites show every update on one orbit. A four-bit queue uses an XOR of two sites per bit. Switching a written cell in a diagnostic copy changes the returning bit and a later write. All three templates fail on an extra update for at least one input.",["FixedQueue","FixedQueue.three_orbit",queueRevision,264],"feedback"],
  ["Reduction to complete tape passes","Replace individual cyclic tag steps with a pass over the old tape. Padding preserves the order of real bits and the reachability of a marked instruction. This proves a fact about the source computation.",["Plan/Pass","Target.reach_iff"]],
  ["Exclude specific dead ends","The alarms 0, 1 and 11 are decidable on all periodic tails. An alternating left tail also admits a fixed-window decision procedure. A separate theorem rules out a five-cell pilot header with distinct 1–6 cell blocks, left period at most four and a detector inside the header.",["Plan/Probe","Probe.correct"]],
];
const open=[
  ["Reuse a queue without extending the seed","A repeating clock already rewrites and rereads one bit. Preserve and revisit several independently changeable bits. Moving data must arrive in the right order and survive each round."],
  ["Expand writable storage","Preserve order, distinguish both bit values and gaps, and make room for an arbitrarily long queue."],
  ["Let data select a queue update","Read the head and the current phase. Append the correct word only on a 1. Distinguish real zeros from padding when advancing the phase."],
  ["Compose passes indefinitely","Recover the full tape and phase at each pass boundary. Prove that every silent pass reestablishes the same conditions for the next pass, including at both ends."],
  ["Detect the marked event","Use a fixed pattern at a fixed physical interval. Prove a hit for the marked event and rule out false reports at every intervening tick."],
  ["Complete the Rule 30 construction in Lean","Give an effective encoder, reader, positive clock and invariant on fixed periodic backgrounds. Instantiate the conditional simulation theorem for all inputs and all times."],
  ["Connect the universal source theorem","Match the marked-instruction convention of a published cyclic tag construction. Fix one universal source machine, vary only the encoded input, and prove both directions of halting equivalence."],
];
function checklist(items,done) {
  return '<div class="checklist">'+items.map(([title,note,ref,demo],index)=>
    '<details '+(!done&&!index?"open":"")+'><summary><span class="box '+(done?'done':'')+'">'+(done?"✓":"")+'</span>'+title+'</summary><div><p>'+note+'</p>'+
    (ref?proof(...ref):"")+(demo?'<a class="source" href="#'+demo+'">Run it →</a>':"")+'</div></details>').join("")+'</div>';
}
export function roadmap() {
  return '<div class="intro"><div><h1>Is Rule 30 universal?</h1><p>The question is open. Rule 30 can now test a count and use the answer. We still need repeated control over growing memory.</p></div><a class="outline" href="'+home+'/blob/main/PROOF_PLAN.md">Full proof plan →</a></div>'+
    '<section class="card headline"><div><span class="eyebrow">Current capability</span><h2>A zero test controls what happens next.</h2>'+
    '<p>The original computer has two bits and 16 instructions. A separate packet reader runs any three-state automaton. Giving two packets variable durations lets it accumulate a signed count as it moves.</p>'+
    '<p>A 27-cell clock turns the count into a fresh register value. Test two words of the same length. The following packets take 432 ticks for zero and 444 for positive. This consumes the count, and the read time must be scheduled in advance.</p></div>'+
    '<div class="counter-demo"><span>Two signs, same program</span><div>++ → 444 ticks</div><span>+− → 432 ticks after test</span><a href="#feedback?demo=clocks&mode=zero&word=%2B%2B&t=3552">Compare both runs →</a></div></section>'+
    '<div class="columns progress"><section class="card"><span class="eyebrow">Lean verified</span><h2>Established results</h2>'+checklist(milestones,true)+'</section>'+
    '<section class="card"><span class="eyebrow pending">Open</span><h2>Path to universality</h2>'+checklist(open,false)+'</section></div>'+
    '<section class="card deep"><h2>Research notes</h2>'+
    '<details open><summary>Lean verified · 28 register transformations</summary><p>Every program has the same effect on the final pair as a list of at most two instructions. There are exactly 28 such effects. For each block T, applying it six times gives the same final state as applying it twice. So a fixed instruction block for each occurrence of one letter and a test on the final pair cannot recognize lengths divisible by three. This restriction concerns the register only. The intermediate transcript can be much longer.</p>'+proof("RegisterPower","Power.normal",programRevision,60)+proof("RegisterPower","Power.no_mod_three",programRevision,88)+'</details>'+
    '<details><summary>Lean verified · the 56-bit message</summary><p>The physical B samples on the same Rule 30 orbit spell RULE 30 in seven bytes. The final sample is at site −308 on tick 316. The recording shows every tick from the browser simulator.</p>'+proof("Print","Serial.message",programRevision,56)+'<a class="source" href="./rule30-demo.mp4">Watch the replay →</a><a class="source" href="./rule30-computer.pdf">Whitepaper (PDF) →</a></details>'+
    '<details open><summary>Lean verified · an indefinitely repeating bit</summary><p>A five-cell patch selects either R or D according to C and loads the result after six ticks. A moving loop then inverts it every three ticks. Changing a single physical write in a diagnostic copy changes arbitrarily late samples. The loop keeps one bit. It has no mechanism for growing a queue.</p>'+proof("Loop","Loop.selector",loopRevision,259)+proof("Loop","Ready.retain_write",loopRevision,275)+'<a class="source" href="#feedback?demo=loop">Follow the bit →</a></details>'+
    '<details><summary>Lean verified · both moving edges together</summary><p>On periodic backgrounds, any finite-state observer of both outward-moving half-lines must eventually repeat. This includes a reader carrying a finite clock. The slower loop travels inside the expanding interval between those two edges.</p>'+proof("Edges","Edges.hit_iff",loopRevision,167)+'</details>'+
    '<details><summary>Lean verified · bounded feedback</summary><p>Write NAND of a register bit and the queue head to the tail. Keep the head as the next register. A shared template for each size works on all inputs through 6, 9 or 12 updates. The four-bit version uses an XOR reader. The examples use initial constants fitted to a fixed horizon, and each fails on the next all-zero-input checkpoint.</p>'+proof("FixedQueue","FixedQueue.causal_two",queueRevision,277)+proof("FixedQueue","FixedQueue.four_orbit",queueRevision,325)+'<a class="source" href="#feedback">Try a diagnostic flip →</a><a class="source" href="'+home+'/blob/'+queueRevision+'/FEEDBACK.md">Read the experiments →</a></details>'+
    '<details><summary>Lean verified · why change the queue?</summary><p>Even an indefinitely working NAND queue of n bits would settle onto a cycle whose period divides 2n + 1. Longer queues alone cannot supply the control we need. Other results constrain small detectors, fast edge readers and exact arrays of tiles.</p>'+proof("QueuePeriod","QueuePeriod.spectrum",boundsRevision,399)+'<a class="source" href="'+home+'/blob/'+boundsRevision+'/BOUNDS.md">Four design limits →</a></details>'+
    '<details><summary>Computational evidence · finding the instruction set</summary><p>A breadth-first search visited 7,360 joint states for the four initial inputs and found 36 actions that restore valid data words. We selected one implementation for each truth table. Lean independently verifies those 16 choices. The search counts are experimental.</p><a class="source" href="'+home+'/blob/'+revision+'/results/register.json">Search record →</a></details>'+
    '<details><summary>Conditional theorem · what remains to be proved</summary><p>Fix a universal machine U. Find two fixed periodic tails and an effective encoder E placing a finite patch between them. For every input y, U(y) must halt exactly when a fixed pattern appears at a fixed interval at some tick of Rule 30 on E(y).</p><p>Lean already derives this kind of equivalence for a source program once a concrete construction satisfies its hypotheses. The missing part is a Rule 30 instance with an effective decoder, clock and invariant.</p>'+proof("Plan/Pass","Construction.correct")+'</details>'+
    '<details><summary>External theorem · cyclic tag universality</summary><p>The planned reduction uses a fixed cyclic tag program from the repaired Neary–Woods construction. A mark means phase h encounters a 1 before the step. An empty queue stays silent. This source theorem sits outside the local Lean build.</p><a class="source" href="https://arxiv.org/pdf/2611.29559v2#page=3">Halava, §2.1, Lemma 1 →</a></details>'+
    '<details><summary>Compare with Rule 110</summary><p>Cook’s construction compiles a universal computation into a periodic setting and shows its interactions compose indefinitely. Rule 30 has several working components on different backgrounds. Their compatibility and unbounded composition remain open.</p><a class="source" href="https://arxiv.org/abs/0906.3248">Cook on Rule 110 →</a></details>'+
    '<p class="minor">Baseline proofs · <a href="'+home+'/commit/'+revision+'">'+revision.slice(0,7)+'</a> · Run <code>make check</code> to verify.</p></section>';
}
