import {icon} from "./player.mjs";
import {proof,branchRevision,polynomialRevision,labRevision,addRevision,returnRevision} from "./research.mjs";

export const headings={
  paired:["Two gates share a register","Every 2,048 ticks, the second gate reads the bit the first gate wrote one round earlier. All 43 program cells return."],
  single:["Choose a three-input gate","The same program applies a Boolean function to A, B and C every round. Watch its output toggle Z."],
  digits:["One defect, a growing counter","Change one cell in a repeating background. Every 384 ticks a fresh scan starts. Follow which digits it reaches."],
  chain:["A chain of decisions","One computed bit selects a receiver. That receiver selects the next, again and again. Watch the first four encounters."],
  forward:["Write a bit and read it back","A two-tick return path supplies the next gate. Flip one write to see which later results depend on it."],
  toffoli:["A loop with an exit","Choose how many times the loop runs. The gate can act on each positive count or once at zero."],
  five:["A five-state switch","One command changes a five-state pulse. Commands B and C differ at just one physical input site."],
  tiles:["Sixteen gates side by side","A single tile holds all sixteen binary gates at once. Every 17 ticks the same outputs return."],
  branch:["A repeating branch program","The flag written by each instruction becomes the input to the next. Watch two rounds on a single row."],
  choose:["Two decisions, one row","The first test selects the expression used by the second. Try changing X from + to a dot."],
  product:["Does X × Y equal Z?","Three signs select packets. A single cell at site zero answers after 294,564 ticks."],
  add:["Add time to a register","A three-bit counter advances once per clock period. The first zero flag marks the sum."],
  router:["Route three bits","Three ordinary cells feed a Toffoli gate, then two commands transform the same register."],
  selector:["Let a bit choose the time","Two cells compute a selector. It gives the moving reader either a short or a long wait."],
  pulses:["Control two writes","Two switches gate a pair of pulses. Each pulse has just one chance to flip the target."],
  lookup:["All four-input functions","Choose a truth table. The layout stays fixed. The simulator finds a cell and a phase that read your function."]
};
const jump=(mode,title,sub,params="")=>`<a class="clock-example" href="#circuits?demo=programs&mode=${mode}${params}"><b>${title}</b><span>${sub}</span>${icon("arrow",15)}</a>`;
const lean=(file,name,n,revision=labRevision)=>proof(file,name,revision,n);
const cite=(file,name,n)=>lean(file,name,n,returnRevision);
const examples=[
  ["paired","Linked gates","Use a previous write","&word=88&state=24&t=4096"],
  ["single","Majority","Two controls high","&word=E8&state=24&t=2048"],
  ["digits","Growing counter","Find digit 3","&word=8&t=3072"],
  ["chain","Four encounters","Compare 01 and 11","&word=01&t=157"],
  ["forward","Return path","Flip a written bit","&flip=1&t=624"],
  ["toffoli","Gate at exit","Wait three rounds","&word=E3&t=12288"],
  ["five","Five states","Change B to C","&word=B&t=1028"],
  ["tiles","Parallel gates","Locate NAND","&word=7&t=6"],
  ["branch","Branch loop","Write and reuse a flag","&word=XH"],
  ["choose","Two decisions","X = 1, Y = 0","&word=%2B.&t=74568"],
  ["product","Multiply","Check 1 × −1 = −1","&word=%2B--&t=294564"],
  ["add","Three-bit sum","Wrap 7 + 2 to 1","&word=%2B%2B&state=7&t=31524"],
  ["router","Routing","Try commands 010","&word=010&t=49"],
  ["selector","Computed address","Flip one physical site","&word=01&flip=1&t=286"],
  ["pulses","Two pulses","Both controls low","&word=11&t=36"],
  ["lookup","Four-bit parity","Tap 4,915, phase 10","&word=6996&state=7&t=551890"]
];

export const caption=s=>({
  paired:"Use one hex digit for each gate. Choose the five initial bits in order A, B, C, D, Z. Try 88 for two AND gates or FC for a counter.",
  single:"Use two hex digits for the eight entries of a truth table. Try E8 for majority, 96 for parity or 80 for AND.",
  digits:"Enter 1–16 launches. Green shows the nearest change from the original tile, measured to the left of the moving reader.",
  chain:s.flip?"Diagnostic copy · One result is inverted just after the first encounter. Compare the second output.":"Enter two input bits. Try 01 for four writes per stage and 11 for three.",
  forward:"Write a gate and a bit for each command. For example, 71 70 means NAND with 1, then NAND with 0. Use up to eight pairs.",
  toffoli:"Use B for the body or E for exit and a count from 0 to 8. In TXAB, T is the target, X is a spare bit and A and B are controls.",
  five:"Use A, B or C. Each state is a different five-cell word. Rewind to see the incoming pulse cross the blank gap.",
  tiles:"Pick a pair XY and one hex digit. The selected gate is highlighted in green. Change the gate to read a different site.",
  branch:"Use H to hold, X to flip, C to clear or S to set. Enter up to three instructions. The display shows two rounds.",
  choose:"Each sign is one input. Use + for one, − for negative one, or a dot for zero. The next test is encoded at tick zero.",
  product:"Enter three signs from + − . for X, Y and Z. Playback starts near the final test. Rewind to see the whole run.",
  add:"Use one to four signs from + − . with a nonnegative sum. Green marks the three taps and the flag.",
  router:"Enter 1–24 commands using 0 and 1. The three register bits are shown in the order A, B, D.",
  selector:s.flip?"Diagnostic copy · Only site 11 is inverted after the sample at tick 11. Jump to tick 286 to compare.":
    "Choose two binary inputs. The first read of the selector is at tick 11. Change that cell with Flip one cell.",
  pulses:"Use two pulse bits. The three starting bits are target T and the two switches A, B.",
  lookup:"Choose four hexadecimal digits or flip outputs in the table below. Input bits run from A to D, with A worth one."
})[s.mode];

function notes(s){
  switch(s.mode){
    case "paired":return [
      "A result used one round later",
      "The first hex digit chooses a gate on A and B. If it returns 1, D flips. The second digit chooses a gate on B and the old D. If it returns 1, Z flips.",
      "Try 88 with ABCDZ = 11000. Both gates are AND. D becomes 1 at tick 2,048. That new value makes Z change at tick 4,096. Play two more rounds to see the initial word return.",
      "In physical order the first five cells are Z D C B A. Each hex digit gives a truth table indexed by the first operand plus twice the second. Both updates use the old register. Four rounds restore all 48 cells in the moving frame.",
      cite("Programmable","Programmable.paired",345)+cite("Programmable","Placed.forever",301)];
    case "single":return [
      "A truth table in the program",
      "The three controls select one bit of the two-digit hexadecimal number. A high bit flips Z. D is a spare bit. Every tick still uses exactly the same Rule 30 update.",
      "Try E8. Its high entries are 3, 5, 6 and 7. These are the cases with at least two high inputs. Choose 11000, then 10000, and compare Z.",
      "Choose bit A + 2B + 4C from the table. The 43 program cells depend on the gate alone. The update and the complete program are verified at every multiple of 2,048 ticks for all 256 gates.",
      cite("Programmable","Programmable.code_ok",331)+cite("Programmable","Placed.forever",301)];
    case "digits":return [
      "What makes this counter grow?",
      "The row starts with one changed cell. Count left from the moving origin to the nearest mismatch with the original pattern. At launches 1, 2, 4 and 8 it is at distances 0, 1, 3 and 5. Those four positions are digits 0 through 3.",
      "Every odd launch reaches digit 0. Every fourth launch reaches at least digit 2. The last two samples zoom in on a digit and its next write. A carry can travel into the following digit.",
      "On launch k > 0 the nearest changed tap is indexed by the largest i for which 2ⁱ divides k. Lean proves a new tap for every i, and infinitely many visits to each. The carry rule is a controlled XOR. The visit schedule is fixed.",
      cite("Ruler","Ruler.counter",535)+cite("RulerCarry","Engine.carry",95)+cite("RulerCarry","Engine.transmits",132)];
    case "chain":return [
      "Who chooses the next receiver?",
      "The selector at tick 11 chooses three writes for 0 or four for 1. A high arrival cell marks the read. Four ticks later the result begins its journey to the next encounter.",
      "Try the intervention. Inverting the first result after the sample reverses the second result 78 ticks later. This diagnostic ends at the second read.",
      "If S = (NOT U) AND V, the ordinary output in stage k is S at tick 63 + 78k + 16S and site −15 − 40k + 16S. A 178-bit window generates a common eventually periodic tape. Four encounters need just the finite prefix used here.",
      cite("Crossing/Infinite","Connect.forever",109)+cite("Crossing/Infinite","Connect.causal",116)+cite("Crossing/Tail","Connect.fixed_tails",107)];
    case "forward":return [
      "Which writes matter?",
      "At each boundary the result is followed by 001. Fourteen ticks later there is a copy. The site to its right takes the complement and a tick later the bit returns. This is the operand of the next gate.",
      "Flip one cell changes the write in the second command, or the first if there is only one. In the example, NAND with 1 preserves the difference. NAND with 0 erases it.",
      "Here a gate reads entry 2x + y with running bit x and argument y. Each packet takes 312 ticks and moves 144 sites left. The 456-cell packet also works as a multiplexer with two independent input fields.",
      cite("Forward","Forward.program",216)+cite("Forward","Forward.change_write",167)+cite("Forward","Forward.mux",399)];
    case "toffoli":return [
      "Run during a loop or at its exit",
      "Choose B3 and TXAB = 0011. Both controls are high. T flips three times. Now choose E3. T stays still until the stop bit at offset 13 rises, when the gate flips T once.",
      "After a positive step the complete layout for a count one smaller is present. The target and the three other bits are the current data. The count itself is used up.",
      "The initial layout has 5,069 + 5,120h sites for count h. Read the four bits at sites t through t + 3 every 3,072 ticks. The same proof covers any finite h. This controller cannot feed its own output back into the aligned count.",
      cite("ToffoliCountdown","ToffoliCountdown.trajectory",216)+cite("ToffoliCountdown","ToffoliCountdown.programmed_finite",361)];
    case "five":return [
      "One raw bit selects an instruction",
      "Start in state 0. Command B sends it to 3. C sends it to 1. Only site 8 changes in the initial command. A third command makes it possible to compose all 120 permutations.",
      "A compiler combines these switches to evaluate any finite Boolean formula. Every initial cell is a constant or a copy of an input bit. A formula can use an input more than once.",
      "This screen directly evolves one gate with a 1,024-tick wait. The general proof uses longer waits to preserve earlier instructions. The required gaps grow as a tower of powers of two. A full formula uses a fixed observation time.",
      cite("FivePulse","Five.receive",205)+cite("FiveFormula","Five.simple",79)+cite("FiveFormula","Formula.physical",193)];
    case "tiles":return [
      "One input pair, sixteen outputs",
      "Each output is at a different cell in the same 232-cell tile. The table gives the actual values six ticks into a cycle. Choose another entry to follow its cell.",
      "NAND, NOR and AND appear next to each other. One tick later Rule 30 combines those three neighbors to produce OR. Different tiles can have independent inputs.",
      "Gate f returns bit 2X + Y of f. Read offset j at physical site t + j when t = 17n + 6. Every tile returns intact after 17 ticks in the moving frame, even if its neighbors carry other data.",
      cite("ClockTiles","ClockTiles.parallel",116)+cite("ClockTiles","ClockTiles.collision",122)];
    case "branch":return [
      "What does the flag control?",
      "Every command contains two tests. The incoming flag enables one. A zero result writes 0 and any other result writes 1. The next command finds this same trit at its starting point.",
      "H keeps the bit. X exchanges 0 and 1. C writes 0. S writes 1. Compare XH with HX. Each round uses the same instructions in the same order.",
      "The compiler prepares the next command by undoing the known clock signal. Each backward tick needs only two bits of memory. Connecting the output of this finite compiler back to its input generates an eventually periodic tape. Rule 30 reads that tape unaided. One bit crosses each round boundary.",
      lean("BranchLoop","BranchLoop.tail",95,branchRevision)+lean("BranchLoop","BranchLoop.checkpoint",144,branchRevision)];
    case "choose":return [
      "An answer becomes an input",
      "Start at flag 0. Test X. If X is zero, the next stage tests the constant 1. Otherwise it tests Y. The second stage is prepared identically for every pair of signs.",
      "Set the starting flag to 1 and the first stage tests the constant 1 instead of X. The two-stage sample times stay the same.",
      "A weighted block for a square adds delay on trit 1. Swapping trits 0 and 1 before and after the other block enables it on 0. The clock converts the selected delay back into a flag. The general proof allows any finite list of expressions.",
      lean("Branch","Branch.checkpoint",151,branchRevision)+lean("Branch","Branch.schedule",187,branchRevision)];
    case "product":return [
      "One comparison at the origin",
      "Each input sign represents +1, −1 or zero. The packet compiler builds the expression X × Y − Z twice, so its delay represents the square of the difference. A low bit at site 0 means the equation holds.",
      "Try +-- and +-+. Only Z changes. Both rows have a 444,645-cell patch and the same observation time.",
      "Each block preserves its trit with delays (0, z, −z). Swaps permute these delays. Concatenation adds them. Replacing the unit block of one expression with another block implements multiplication. Lean proves this for all integer polynomials on signed words.",
      lean("Polynomial","Polynomial.decide_zero",228,polynomialRevision)+lean("Diophantine","Diophantine.check",76,polynomialRevision)];
    case "add":return [
      "Count down and count up",
      "Start at any phase from 0 to 7. Each plus adds a unit of delay. Each minus removes one. A dot leaves it unchanged. The first poll with flag 0 marks the final phase.",
      "Choose 7 and ++. The register shows 7, then 0, then 1. Widening the register gives a larger range.",
      "Read bits at distances 3, 6 and 7 left of the trit, nearest first. The eight phases have distinct codes. The register advances with the clock. The delay determines which phase is present when the stop flag arrives.",
      lean("Accumulator","Accumulator.transfer",224,addRevision)+lean("Accumulator","Accumulator.add",246,addRevision)];
    case "router":return [
      "Two commands, 192 permutations",
      "The loader flips D when A and B are both zero. Command 1 inverts A and D. Command 0 leaves A unchanged. When A is zero it toggles D if B is zero. When A is one it replaces B, D by NOT D, B.",
      "Try 01 and 10 with input 000. Both finish at tick 34. The recorded bits differ because the two operations do not commute.",
      "The loader takes eight ticks. Then command 0 takes 15 ticks and moves left seven sites. Command 1 takes 11 ticks and moves left five. Read A, B, D at packet offsets 0, 3, 6. A change of coordinates gives exactly 192 transformations.",
      lean("RoutingLoad","Triple.execute",108)+lean("RoutingPower","Triple.realize",151)];
    case "selector":return [
      "Who chooses the delay?",
      "Inputs U and V occupy sites 17 and 18. At tick 11 site 11 holds (NOT U) AND V. With 0 the receiver reads at tick 59. With 1 it reads at tick 75, after another rewrite.",
      "The answer reaches site 208 on tick 286 in both cases. Flip only the computed selector and compare this last cell. The original U and V stay fixed.",
      "The diagnostic copy has exactly one intervention. The ordinary run requires none. Lean verifies both initial bits, the selector, the ordinary read and the opposite diagnostic result at the same site and tick.",
      lean("Crossing/Branch","Branch.computed",101)+lean("Crossing/Branch","Branch.fixed",118)];
    case "pulses":return [
      "Switches that gate a write",
      "The target is at site 0. The switches are at sites 1 and 3. Only a pair of zeros lets a high pulse invert the target. Try changing one switch while keeping both pulses at 1.",
      "Pulses at sites 8 and 72 reach the moving target on ticks 4 and 36. When both controls are low, a pair of writes restores the original value.",
      "More widely spaced pulses allow arbitrary finite numbers of controls and writes. Different stages can also hand off a single running bit. The general waiting-time bounds grow rapidly.",
      lean("Pulse","Pulse.controlled",386)+lean("PulseChain","Chain.programmed",223)];
    case "lookup":return [
      "Choose the reader",
      `The four sites A, B, C, D have weights 1, 2, 4 and 8. Together they select one bit of 0x${s.word}. Read column ${s.column} on phase ${s.phase}. Its physical site is the column number minus the tick.`,
      "Change a truth table bit below. The input patch stays the same and a different tap or phase reads the new function. The first sample repeats every 16 ticks.",
      "By tick 520 the 16 inputs are different phases of one cycle on an initial strip. A longer synchronized strip supplies 65,536 truth tables after rotation. The external observer chooses the tap. Routing this result into another arbitrary gate is a separate task.",
      lean("Lookup","Lookup.lookup",114)+lean("Lookup","Lookup.stationary",138)];
  }
}

const binary=n=>n.toString(2).padStart(4,"0").split("").reverse().join("");
export function programLesson(s) {
  const [h,p,q,math,links]=notes(s), active=examples.findIndex(a=>a[0]===s.mode);
  let side;
  if(s.mode==="tiles") {
    side=`<h2>All gates · XY = ${s.events[0].value}</h2><p>Read at tick 6. Select a gate to highlight its site.</p><div class="lookup-table">${[...s.events[1].all].map((v,i)=>{
      const op=i.toString(16).toUpperCase();
      return `<button data-opcode="${op}" class="${op===s.word?"selected":""}" aria-label="Gate ${op} gives ${v}">${op}<b>${v}</b></button>`;
    }).join("")}</div>`;
  } else if(s.mode==="lookup") {
    side=`<h2>Truth table · 0x${s.word}</h2><p>Click a row to flip its output. The highlighted row is the selected input.</p>
      <div class="lookup-table">${Array.from({length:16},(_,i)=>{
        const bit=(s.table>>>i)&1;
        return `<button data-mask="${i}" class="${i===s.state?"selected":""}" aria-label="Change output for ${binary(i)} from ${bit}">${binary(i)}<b>${bit}</b></button>`;
      }).join("")}</div>
      <div class="preset-list">${[["6996","Parity"],["8000","AND"],["FFFE","OR"],["E880","At least three"]].map(([hex,name])=>`<button class="source" data-preset="${hex}">${name} →</button>`).join("")}</div>`;
  } else {
    side=`<h2>More programs</h2>${Array.from({length:4},(_,i)=>{
      const data=examples[(active+i+1)%examples.length];
      return jump(...data);
    }).join("")}<p>Change Mode above to try all sixteen programs. Each has its own initial encoding.</p>`;
  }
  return `<section class="card"><h2>${h}</h2><p>${p}</p><p>${q}</p>
    <details><summary>Math and Lean proofs</summary><p>${math}</p>${links}</details>
    </section><section class="card">${side}</section>`;
}
