import {flowLesson} from "./flow-view.mjs";
import {GATES} from "./engine.mjs";

export const controllerTitles={
  compose:["Two gates, one live connection","The first gate sends a bit to site 2. The second uses it alongside A or B. Two fixed patterns report the answers in order, then stay silent forever.",
    "Try 6/2/A with AB = 11. Flip the sum at tick 64. The carry changes from 1 at tick 140 to 0 at tick 92. Pick other gates below."],
  outputs:["Two answers from the same inputs","The same two cells receive two answers in sequence. Choose two gates independently to try any of the 256 ways to map two bits to two bits.",
    "Try 6/8 for sum and carry. The first transfer supplies B. Flip that capture to check that both answers use the bit actually stored."],
  travelpair:["Two registers feed each other","Each NAND writes its answer into X and moves the old X into Y. The next operation sees both. On a repeating background this handoff can continue forever.",
    "Use N for NAND and T to toggle Y. Try NNNNNN or TNNNTT with any two inputs. Each command is already encoded in the initial row."],
  frontnor:["A NAND starts a chain of NOR gates","Two cells supply NAND. Its result meets a fresh bit two sites away. The next site receives their NOR and feeds it to another gate.",
    "Enter up to eight bits. With XY = 11 try 00101. Compare the OR checkpoint with the next NOR output."],
  recall:["What survives a clear?","Run two NANDs and clear the register. Sixteen cells farther right remember the answers to all sixteen two-input gates. One of them decides whether the detector ever fires.",
    "Select a gate below or enter its hex digit. In the AND example, flip site 70 after tick 300 and watch what happens to the first report."],
  reload:["Use the answer after a clear","First erase the register. Then bring a stored gate answer back to the same cell. The next NAND reads that result and writes again on the same run.",
    "A and B feed the chosen gate. C feeds the final NAND. Playback starts just before the first input arrives. Rewind to see the preparation."],
  tasks:["A program with loads and tests","A single starting row contains the instructions, the inputs and the test schedule. The first test that sees one ends the program.",
    "Separate up to 12 steps with /. A load like 610 means gate 6 on inputs 10. Add up to three loads. The other commands are 0, 1, − and ?."],
  storecmd:["Write, clear and test","A one-bit accumulator lives at site 2. Each command arrives from the left. A test can end the run before the last instruction.",
    "Use up to 16 steps. A digit applies NAND with that bit, − clears, and ? tests. Try 111?01 and 11?01 to compare two outcomes."],
  select:["Choose a gate by waiting","The program selects any two-input gate by specifying how long to keep a four-tick loop running. The two input sites stay fixed.",
    "Choose any hex gate and AB. For gate 5, compare 00 with 01. Both report, but at different times. Then change A."],
  quick:["A register every eight ticks","Two cells keep a copy of one bit. Every round writes a new value. At least once every 17 rounds the next value comes directly from site 4.",
    "Try 4CB3F1163 for the longest wait or 95AEBB for eight high sums. Flip the first transferred bit halfway through its journey."],
  gate8:["Feed any gate into NAND","A chosen function of A and B fills both register cells after eight rounds. The ninth round combines that result with C.",
    "Enter a gate from 0 to F and choose ABC. Compare ticks 64 and 72. Keep A and B fixed and change only C."],
  chain8:["Two NANDs in 32 ticks","The same two stationary cells supply the first NAND result to a second NAND. A fixed detector can observe both answers.",
    "Enter A, B and C as three bits. Try 111, 101 and 100 to see an early alarm, a late alarm or neither."],
  beacon:["Which station will keep running?","A Boolean gate selects between two clock positions. One station reports repeatedly. The other stays silent for the entire orbit.",
    "Enter one gate, 0 through F. For XOR, compare 10 with 11. Changing one input moves the active clock seven sites."],
  schedule:["Program eight branch decisions","Choose the decisions in advance. The compiler puts thirteen bits in the initial row, and the controller takes the requested path on each of its first eight visits.",
    "Enter exactly eight bits, earliest first. Choose a result below to jump to its detector reading."],
  adder:["Add two distant bits","After 63 quiet rounds the controller reports the low bit and carry of A + B. The two original inputs can still be read separately afterward.",
    "Try 11 for a carry or 10 for a sum of one. Rewind to find the two input cells. Playback begins just before the first arithmetic result."],
  front:["Write into untouched cells","Two input bits determine what a traveling signal writes into fresh cells on its left. The same answer appears at another new site every 390 ticks.",
    "Choose NAND or Y implies X. Enter XY. Compare the gate result with the unmodified background at sites −522, −618 and farther left."],
  live:["Program all 256 state maps","A two-bit state selects a physical read. That result selects a second read, and the pair drives a programmable transition. Try rewriting the four choices.",
    "Each digit gives the next state for 00, 01, 10 or 11, in that order. Enter up to six tables separated by /. Flip the first selected bit to redirect the second read."],
  twin:["One NAND feeds the next","A gate visits the same target twice. Its output becomes an input to the next gate. When the supplied commands run out, the repeated background keeps inverting the bit.",
    "Use up to six CZ pairs separated by /. Try 11 to copy, 10 to invert, 00 to set, or 01 to clear."],
  target:["Write into a stored target","Each record brings an enable bit and an old target. A gate updates that target and forwards the result to the next gate.",
    "Enter up to eight BD pairs without spaces. Try 111010 and flip the first write. Then use 110010 to see an early reset."],
  supply:["A repeating supply of targets","The starting row contains a cycle of records. Every 330 ticks another old target becomes the next input. The same rule runs without a last record.",
    "Enter up to eight BD pairs without spaces. Try 111010. Every third record inverts the running bit. Flip the first write to reverse the later outputs."],
  mini:["A new write every 28 ticks","A stored target becomes the next operand on a single Rule 30 run. After a finite program, the fixed background supplies more targets forever.",
    "Use up to eight BD pairs without spaces, or − for no initial pairs. Flip the first output after the finite program and compare every later bit."],
};

export const controllerNotes={
  compose:["The sum becomes a carry input",
    "For 6/2/A the first gate computes A XOR B. The second tests A AND NOT V, where V is the captured sum. That is exactly the carry bit. For input 11 the reports occur at 60 and 140.",
    "The clock patch has the same length for all four inputs of a program. It gives the circuit time to finish, then prevents every later report. Extending the program while it runs remains open.",
    "The two patterns on sites −6 through 8 are 101010111001011 and 101010111011100. Four ticks after the first report its bit reaches site 2. Supplying either V here yields H(A,V) or H(B,V) as the only further report. Lean covers all 512 programs and both values at the handoff.",
    "QUICK_COMPOSITION",["QuickComposition","Code.composition",18],["QuickDependent","Label.circuit",49],["QuickComposition","Code.apart",44]],
  outputs:["Read two bits in sequence",
    "For 6/8 the transfer at number 12 carries XOR and number 13 carries AND. These are the low and high bits of the sum. Earlier transfers still happen. The reader counts them to find the two answers.",
    "Every transfer passes site 4 to site 2 in four ticks. The first of these carries input B. The diagnostic changes only this captured bit. The second transfer gives NAND before either selected result.",
    "A transfer begins when sites −6 through 3 read 1010101110 and site 4 or 5 is high. Every block of 17 passes contains one. The first-return map is injective. A 23-bit program fixes both opcodes, independent of sites 2 and 8.",
    "QUICK_RETURN",["QuickPair","Pair.computer",40],["QuickPair","Pair.diagnostic",62],["QuickStop","Return.correct",43]],
  travelpair:["The last two values of X",
    "The initial bits at 175 and 177 appear at 0 and 34 after 687 ticks. Each N uses both registers and writes the pair NAND(X,Y), X. A T keeps X and flips Y. The control cell is 29 sites left of X.",
    "With N alone the state 11 becomes 01, then 10, then 11. The handoff repeats forever on the proved periodic background, with just two registers. The player prepares the finite row for your selected number of commands.",
    "For a pure NAND loop, X is at −403n and Y at −403n + 34 on tick 687 + 1560n. Toggle takes 195 ticks and moves 48 sites left. Each register is a literal cell.",
    "TRAVELING_PAIR",["PairComputer","Launch.feedback",41],["PairComputer","Launch.orbit",20],["PairComputer","Launch.common",81]],
  frontnor:["From a fresh bit to the next NOR",
    "The state and the incoming bit form OR after 780 ticks. The complement appears 1,170 ticks later. That complement is already in place for the next OR.",
    "The player compiles enough cells for the finite word shown. The proof also covers a chain supplied forever, with a repeating background for a repeating input stream. The loop carries a single computed bit.",
    "At tick 1943 + 1950n, read the state at j = −513 − 518n and the operand at j − 2. The OR reaches j − 211. The NOR reaches j − 518.",
    "TRAVELING_NOR",["PulseComputer","Launch.feedback",35],["PulseComputer","Launch.orbit",21]],
  recall:["Sixteen answers in one row",
    "The initial data word occupies sites 2 through 16. The first two instructions write NAND results at site 2, then a clear writes zero. At tick 300 all four input choices agree everywhere through site 36. The answers lie beyond the old word.",
    "For AND on 11 the first report arrives at tick 626. In a diagnostic copy, changing only the bit at site 70 makes the detector silent forever. Choosing a different gate changes the number of four-tick passes after the clear.",
    "For gate g take bit A + 2B of its truth table. At tick 300 this equals the bit at the indicated site. Inverting that one bit reverses the eventual report on the encoded rows. The proof covers the whole infinite future on a negative case.",
    "WATCH_STORE",["WatchForcing","Recall.read_back",53],["WatchValues","Recall.simultaneous",33]],
  reload:["From storage to the next instruction",
    "At tick 2,694 the entire row through site 32 has lost the distinction between the four input pairs. Sixteen separate sites from 33 to 88 hold the answers. A 206-tick decoder brings the chosen value to site 2.",
    "At 2,900 that value meets C at site −5. At 3,000 the new result is back in the register. A one reports at 3,001. A zero leads to permanent silence. The gate and all three input bits are chosen before the run.",
    "Q(2900) = g(A,B) and Q(3000) = NAND(Q(2900), C). The load works from any finite right word, with arbitrary remaining commands. The proof identifies equal values at the archive and register. The single-cell intervention in After a clear uses a separate decoder.",
    "WATCH_LOAD",["WatchWrite","Replay.write_back",20],["WatchWrite","Replay.terminal",48]],
  tasks:["A finite sequence with early exit",
    "A load takes 2,900 ticks. A digit computes NAND with the current bit. A dash clears. A question mark reports one tick later if the bit is one. All ordinary steps that continue take 100 ticks. A final test is automatic.",
    "In the example XOR on 10 gives one, so NAND with one gives zero and the test lets the program continue. AND on 11 then gives one. Try changing the first load to 611 to exit at the earlier test.",
    "If k is the accumulated cost in units of 100 ticks before the first successful test, the first 01 occurs at 100k + 1. If every test fails, the detector stays silent forever. The fixed period-155 wall is shared by all programs. Each load uses new literal operands.",
    "WATCH_LOAD",["WatchBatch","Replay.timing",97],["WatchBatch","Replay.wall",121]],
  storecmd:["The accumulator and its history",
    "Site 2 starts high. The input to each NAND sits at −5 at the start of the instruction. A zero input sets the accumulator to one. A one input toggles it. The only way to stop early is a test on one.",
    "Watch sites 0 and 1 for 01. A final test is implicit. Even a clear leaves information in the growing right word. Knowing how many full steps ran lets us recover the original word and those commands.",
    "Every silent instruction restores the remaining program. The right word gains 100 bits per completed operation for this seed. The history theorem proves uniqueness given the right word and the step count.",
    "WATCH_STORE",["WatchScan","Store.exact_time",74],["WatchHistory","Store.recover",163]],
  select:["A pass count is an opcode",
    "Sites 15 and 54 supply A and B. All 16 choices have the same right side for given inputs. The initial program on the left determines when the four-tick passes give way to alternating six- and four-tick passes.",
    "At tick 20, site 35 holds XOR. If only A changes, this is the only different site anywhere on the row at that tick. Gate 5 uses 25 passes. Its answer is NOT A, even though changing B can change the report time.",
    "The input is 0x220AB6 with A in bit 13 and B in bit 52 of the word starting at site 2. The proof checks a first report for each true entry, or arrival in a closed silent set. All bits above the low 1,024 may vary.",
    "WATCH_PROGRAM",["WatchSelect","Select.evaluate",127],["WatchSelect","Select.literal",144]],

  quick:["When does a bit actually move?",
    "Q occupies sites 1 and 2. A, B and C occupy 3, 4 and 5. If Q is one, A is zero and B or C is one, site 4 passes its bit to site 2 in four ticks. Four ticks later both copies of Q hold that bit.",
    "The default row waits 16 rounds before the first transfer. Flip site 2 at tick 132 to change the answer at 136. In the ordinary run three ones at tick 134 signal a high sum. Three zeros at 135 announce the next zero register.",
    "Q′ = NAND(Q, ¬A ∧ ¬B ∧ C). At offset 6 the sum signal is Q ∧ (A XOR (B ∨ C)). Lean rules out 17 consecutive rounds without a transfer and nine consecutive high sums. Both bounds are tight. A recurring transfer need not trigger the zero alarm.",
    "QUICK_ACTIVITY",["QuickTransfer","Ready.recurring",124],["QuickActivity","Quick.sharp",123]],
  gate8:["A reusable result",
    "A and B start at 22 and 23. A separate bit C starts at 5. The chosen gate result appears at both sites 1 and 2 at tick 64. The three neighboring cells provide the next operand.",
    "A 000 at sites 0 through 2 at tick 63 means the gate returned zero. The same detector at 71 reports the zero case for the second answer. The two cells are ready again at tick 72.",
    "Let v be bit A + 2B of the opcode. Q(64) = v and Q(72) = ¬(v ∧ C). The proof allows an arbitrary suffix above bit 68. Arbitrary continuations are not automatically valid new gate blocks.",
    "QUICK_CLOCK",["QuickProgram","Program.output",100],["QuickProgram","Program.reuse",121]],
  chain8:["One register, two results",
    "The first NAND consumes A and B. The next uses its result and C. Both operations occupy the same pair of register cells. The second answer overwrites the first.",
    "The detector reads 000 at sites 0 to 2 exactly when a zero is about to appear. In the first 32 ticks the only possible alarms are at 23 for the first answer or 31 for the second.",
    "Set bits 4, 11 and 16 of the prepared right word to A, B and ¬C. The clock gives Q(24) = NAND(A,B) and Q(32) = NAND(Q(24),C). These equalities hold independently of the higher suffix.",
    "QUICK_CLOCK",["QuickChain","Chain.result",74],["QuickChain","Chain.signals",92]],
  beacon:["One choice with a lasting effect",
    "A true answer activates the west clock at site 8. A false answer puts the east clock at 15 in charge. From tick 57 the selected clock advances its own register every eight ticks.",
    "Both detectors run from tick zero. On the selected side a high sum keeps returning. The other detector never matches, even during startup. The decision is permanent in this layout.",
    "The west beacon is 00111 at sites 5 through 9. The east beacon is 0011011000111 at sites 4 through 16. Every block of 17 rounds has a transfer that forces a high sum. The theorem allows an arbitrary extra finite suffix.",
    "QUICK_CHOICE",["QuickDecision","Decision.recurring",149],["QuickChoice","Decision.reuse",55]],
  schedule:["The first eight rounds are programmable",
    "The compiler chooses one of 256 initial patterns for sites 5 through 17. Each decision is taken six ticks into a 373-tick cycle. The controller reads the changed row again on its next pass.",
    "Choose a different sequence. The left background and the controller are identical in all 256 runs. This proves that any eight decisions are possible. It leaves arbitrary lengths open.",
    "The target bits are indexed least significant first. At tick 373k + 6 the 381-cell detector matches exactly for a requested one, for k from 0 to 7. All intervening detector phases are checked.",
    "SENSOR_SYNTH",["SensorRescan","Rescan.prescribed",49],["SensorRescan","Rescan.reports",34]],
  adder:["A sum followed by the original bits",
    "Only sites 5,656 and 5,696 vary. At tick 23,505 the detector gives A XOR B. At 23,878 it gives A AND B. Together they encode the sum, with the low bit first.",
    "The controller keeps reading. It reports B separately on round 68 and A on round 69. That is evidence of preserved information after arithmetic. The layout is designed for this finite sequence of operations.",
    "Rounds 0 to 62 all read zero. The next nine samples are XOR, AND, NAND, ¬A, NOR, B, A, A, ¬A. For all four input choices the 381-site detector agrees at every tick up to 26,855.",
    "SENSOR_SYNTH",["SensorAdder","Adder.adder",115],["SensorAdder","Adder.reports",94]],
  front:["A fresh destination every time",
    "At each arrival the unmodified background bit would be zero. Until that tick the whole region at and to the left of the target had followed the original periodic background. A zero answer leaves that site unchanged.",
    "The same two inputs also affect a bank moving to the right. This replay first shows two writes in that bank, then follows the leading edge to the left. The repeated answers are copies of a single gate value.",
    "At all n ≥ 0, site −522 − 96n at tick 1990 + 390n equals the selected gate. The earlier samples at 1941 + 390n use a moving coordinate. The proof checks the front by induction over a 390-tick return.",
    "TRAVELING_NAND",["FrontAbsolute","Gate.new_site",143],["FrontAbsolute","Gate.schedule",114]],
  live:["Use a bit to choose where to look",
    "The first state bit chooses one of two sites. Its selected value determines where the next read takes place. Two swaps put the input pair back together. Eleven more operations realize the map specified by four digits.",
    "The table 2330 maps 00 to 10, 01 and 10 to 11, and 11 to 00. Those are NAND and XOR. Repeating this table keeps processing the same two-bit state. Any sequence of tables can be specified in advance.",
    "There are 4⁴ = 256 functions on the four states. For round n start at t = 1950n, j = −1170n. The two reads occur at t + 5 and t + 155. With 2330 repeated, changing one selected bit changes every later pair.",
    "LIVE_FEEDBACK",["Crossing/EchoMachine","Live.verified",123],["Crossing/EchoFeedback","Feedback.permanent",96]],
  twin:["Two ways to read the same gate",
    "The first NAND produces G. Each command supplies a control C and old target Z. At the first visit three cells contain C, G, Z. Four ticks later they contain the equality test C = G, the same G and the same Z.",
    "Either input pair has the same NAND. Its result toggles Z when it is one. The changed bit becomes G for the next instruction 676 ticks later. After the last command the machine keeps running on 10.",
    "F = Z XOR NAND(C,G). The two input visits are at offsets 47 and 51. The write is at offset 65. The causal theorem relates changing just this cell to every subsequent visit, up to the next command with C = 0.",
    "TWIN_NAND",["RecurrentTwinClock","Twin.transfers",61],["RecurrentTwinCausal","Twin.target_change",31]],
  target:["A target bit already in the row",
    "Read each pair as B followed by D. B is a control and D is an independently supplied target. When both X and B are one, the target flips. Otherwise its old value survives.",
    "The same target moves one site right per tick. Read its old value twice, then its new value and the next gate’s incoming operand. Flip a single write in the comparison run to check this transfer.",
    "For step k start at t = 2 + 330k and j = −2 − 152k. D is at j − 228 at offset 228, and j − 145 at offset 311. The bit at j − 144 at offset 312 becomes the operand at j − 152 at offset 330.",
    "PACKET_TARGET",["PacketTargetFlow","Stage.after",103],["PacketTargetRun","Packets.stageAt",67]],
  supply:["A cycle of old targets",
    "The same pair sequence repeats indefinitely. B = 0 forces the next bit to D. When B = 1, D = 0 copies X and D = 1 inverts it. Each output becomes the next input.",
    "Try a cycle with no zero control. Flipping the first written bit reverses every later result. A zero control breaks this dependence. The periodic left tail can depend on the cycle. Both initial values of X share it.",
    "At every k the step starts at t = 330k, j = −2 − 152k. The result at offset 312 is the physical input to the next stage. The replay compiles the part of the periodic continuation inside its viewing cone.",
    "PACKET_SUPPLY",["PacketSupplyRead","Supply.records",41],["PacketSupplyRead","Supply.reversed",69]],
  mini:["The short write cycle",
    "The record BD supplies an enable B and a target D. The gate writes D XOR (X AND B). Its output becomes X for the next record. Follow a single target through three cells on the same right-moving path.",
    "Every program uses the same periodic background. After the finite list, 11 repeats, so the running bit alternates. This is an indefinitely reusable one-bit state. Choosing arbitrary future records based on past writes remains open.",
    "At t = 28k and j = −2 − 12k, observe D at j − 5 after nine ticks. The new target at j − 4 one tick later becomes the operand at j − 12 after 28 ticks. The common left period has 11,510 cells.",
    "MINI",["MiniPhysical","Mini.events",55],["MiniChange","Mini.changed",34],["MiniLoad","Mini.replacement",25]],
};


const inspect=(title,text,rows)=>`<h2>${title}</h2><p>${text}</p><div class="revisit-list">${
  rows.map(([t,k,v])=>`<button data-revisit="${t}"><span>${k}</span><b>${v}</b><small>t ${t.toLocaleString("en-US")}</small></button>`).join("")
}</div>`;
const link=(mode,word,state,t,title,sub)=>`<a href="#circuits?demo=growth&mode=${mode}&word=${encodeURIComponent(word)}&state=${state}&t=${t}"><span>${title}</span><b>${sub}</b><small>t ${t}</small></a>`;

export function controllerTimeline(s){
  if(s.flow)return flowLesson(s);
  if(s.mode==="travelpair")return inspect("Trace the two registers",
    "Jump to each instruction. The pair on the right becomes the input of the next row.",
    s.history.map(({t,op,x,y,out})=>[t,op==="N"?"NAND":"Toggle",String(x)+y+" → "+out]));
  if(s.mode==="frontnor")return inspect("Follow the NOR result",
    "Read each pair and follow its answer into the following gate.",
    s.sequence.map(({t,x,b,next})=>[t,"NOR("+x+", "+b+")","Next = "+next]));
  if(s.mode==="quick")return `<h2>Two sharp bounds</h2><p>Choose one extreme. The same stationary detector watches both examples.</p><div class="revisit-list">${
    link("quick","4CB3F1163",0,128,"Longest wait","Transfer 17")+
    link("quick","4CB3F1163",0,132,"Capture B","Site 2")+
    link("quick","4CB3F1163",0,136,"Next value","Register")+
    link("quick","95AEBB",0,62,"Eight sums","111")+
    link("quick","95AEBB",0,70,"Ninth sum","Low")
  }</div>`;
  if(s.mode==="select"||s.mode==="recall"||s.mode==="reload"){
    const t=s.mode==="reload"?2900:s.mode==="recall"?300:20;
    return `<h2>Try all four input pairs</h2><p>Keep the gate${s.mode==="reload"?" and C":""} fixed. Compare the selected answer before the next step.</p>
      <div class="revisit-list">${["00","01","10","11"].map((ab,i)=>{
        const v=parseInt(s.word,16)>>(+ab[0]+2*ab[1])&1;
        return link(s.mode,s.word,s.mode==="reload"?2*i+(s.state&1):i,t,"AB = "+ab,GATES[parseInt(s.word,16)].name+" → "+v);
      }).join("")}</div>`;
  }
  if(s.mode==="storecmd"||s.mode==="tasks")return inspect("Follow each instruction",
    "Each row shows the register on entry. The last test is automatic unless an earlier one succeeds.",
    (s.log??s.writes).map(({t,c,k,q})=>[t,"Step "+(c??k),"Q = "+q]));
  if(s.mode==="schedule")return inspect("Your requested sequence",
    "Sites 5 to 17 start with "+s.input+". Choose a round to inspect the actual decision bit.",
    s.visits.map(({t,q},i)=>[t+6,"Round "+i,s.word[i]+" → "+q]));
  if(s.mode==="adder")return inspect("Read the arithmetic",
    "The first 63 rounds all give zero. The last nine sample times are listed below.",
    s.visits.slice(63).map(({t,q},i)=>[t+6,s.operation[i],q]));
  if(s.mode==="front")return inspect("Fresh destinations","The same gate answer appears 96 sites farther left at each visit.",
    s.arrivals.map(({t,p,bit})=>[t,"Site "+p,"Bit "+bit]));
  if(s.mode==="beacon")return inspect("Signal times","These are the first matches at the active station. Choose one to inspect its full pattern.",
    s.lamps.slice(0,8).map((t,i)=>[t,"Pulse "+(i+1),s.west?"West":"East"]));
  if(s.mode==="live")return inspect("Two reads per decision",
    "Choose a row to see the selected second site. The last digit is the next state.",
    s.decisions.map(({t,first,second,next})=>[t+155,first+" → "+second,"Q = "+next]));
  if(s.mode==="twin")return inspect("Follow the output","Each line gives the command CZ, the old G and the bit received at the next gate.",
    s.chain.map(({t,c,z,g,next})=>[t+84,"CZ = "+c+z,g+" → "+next]));
  if(s.stages)return inspect("What arrives at the next gate?","Each step consumes an old target D. Follow the running input X through each record BD.",
    s.stages.map(({t,x,b,d,next})=>[t+(s.mode==="mini"?28:330),"BD = "+b+d,"X "+x+" → "+next]));
  if(s.mode==="gate8"||s.mode==="chain8")return inspect("From one gate to the next",
    "A 000 pattern announces a zero one tick before it appears on both register cells.",
    s.events.slice(-4).map(e=>[e.tick,e.label,e.value]));
}
