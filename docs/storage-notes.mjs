import {memoryTitles,memoryCaption,memoryLesson} from "./memory-notes.mjs";
import {proof,storageRevision} from "./research.mjs";

export const storageTitles={
  ...memoryTitles,
  store:["A command comes back","Read a NAND program twice. Change one command at the instant it is used and see what the next pass remembers."],
  reread:["Two bits control a later gate","Watch two neighboring writes return to a third cell. One stored bit decides whether the other has an effect."],
  bank:["A pair sets the next visit","Two cells are written at tick 5. Their result helps determine when the writing operation is ready again."],
  signed:["A counter crosses zero","Start with a signed integer. Follow the same moving register as it adds one every 384 ticks."],
  seven:["An answer that keeps returning","Two input bits control a seven-state register. After the AND gate finishes, the answer moves left by 49 cells every 112 ticks."],
  actions:["Four cells, 8,192 actions","Choose a sequence of actions. The simulator finds when to sample a fixed clock so the four cells show those changes."]
};
export function storageCaption(s){
  if(Object.hasOwn(memoryTitles,s.mode))return memoryCaption(s);
  switch(s.mode){
    case "store":return s.flip?`Diagnostic copy · One cell at site ${s.edit[1]} is inverted after tick ${s.edit[0]}. The second pass reads ${s.changed}.`:
      "Enter up to five command bits, then / and an address starting at 0. Try Flip one cell to compare the next pass.";
    case "reread":return s.flip?`Diagnostic copy · Only the middle cell C at site ${s.edit[1]} changes after tick ${s.edit[0]}.`:
      "Select digit 0–4. First visit 0 and 1 give opposite masks. Flip one cell to see the effect two visits later.";
    case "bank":return s.flip?"Diagnostic copy · Flip only the first bit of the second write, at site 5 after tick 5.":
      "Enter U and V as two bits. Try 10 and then Flip one cell. The time to the next visit changes.";
    case "signed":return "Start between −4 and 4. The display uses five taps to read nine successive integers.";
    case "seven":return "Enter 00, 01, 10 or 11. Select Y0 to see the first answer and Y1 to watch it move.";
    case "actions":return "Enter up to four hex actions from 0 to 1FFF with slashes between them. The chosen actions determine the read times.";
  }
}
const lean=(file,name,line)=>proof(file,name,storageRevision,line);
const note=(file)=>`<a class="source" href="https://github.com/skryl/rule30/blob/${storageRevision}/${file}.md">Read the construction →</a>`;
const jumps=items=>`<div class="revisit-list">${items.map(([tick,title,bits])=>`<button data-revisit="${tick}"><span>${title}</span><b>${bits}</b><small>t ${tick.toLocaleString("en-US")}</small></button>`).join("")}</div>`;
function describe(s){
  switch(s.mode){
    case "store":return [
      "Follow one address",
      `Each pair shows the input and command bit. Three ticks later their NAND becomes the next input. The complete strip returns after ${s.lap.toLocaleString("en-US")} ticks in the moving frame.`,
      "In the diagnostic copy the changed command survives. The other commands stay intact. Later outputs may change because they depend on earlier gates. The ordinary run has no writes from outside.",
      "At tick 3i the seven cells at moving offsets −6i−6 through −6i spell 0001b0a. Three ticks later the first holds NAND(a,b). The proof allows arbitrary finite command words and any finite sequence of separate edits. Making the computer choose these edits remains open.",
      lean("NandRewrite","NandStore.checkpoint",173)+lean("NandLoad","NandStore.restored_code",95)+note("NAND_STORE"),
      `<h2>Second pass</h2><p>Compare command → result in two runs. Select an address to jump to its read.</p>
      <div class="store-table"><div><span>Address</span><span>Ordinary</span><span>Edited</span></div>
      ${s.comparisonRows.map(({tick,normal,edited},i)=>`<button data-revisit="${tick}" class="${normal[0]!==edited[0]?"changed":""}"><b>${i}</b><span>${normal.join(" → ")}</span><span>${edited.join(" → ")}</span></button>`).join("")}</div>`];
    case "reread":return [
      "Why the mask matters",
      `The gate writes D XOR (C OR B). If B is 1 the output ignores C. If B is 0, changing C flips the result. Here one visit takes ${s.lap.toLocaleString("en-US")} ticks.`,
      "After two visits, ordinary and edited copies have the same D and the same B. Only C differs in this three-cell window. Changing First visit selects the opposite mask.",
      "At digit i the period P is 384 times 2ⁱ. B complements after P ticks. In two periods there are exactly P zeros in B. Each one toggles the difference in D between copies. Because P is even the difference cancels. The next update can therefore test the effect of C in isolation.",
      lean("RulerReturn","Logic.recurrent",121)+lean("RulerReturn","Logic.single",163)+note("RULER_RETURN"),
      "<h2>Receiving cells</h2><p>Read D, C and B before each gate. The first sample precedes any diagnostic flip.</p>"+
      jumps([1,3,5].map(i=>[s.events[i].tick,s.events[i].label,s.events[i].raw]))];
    case "bank":return [
      "A timing decision",
      `The first visit loads U and V. The second write is U XOR V and V. The marker at tick 32 is ${s.events[2].value}. The next visit starts at tick ${s.nextVisit}.`,
      "Every round takes 36 ticks and travels 16 sites left. Four ticks after a 10 marker the bank is ready. The marker cycle has three phases.",
      "Let B be the first bit after the second write. The marker is (¬U AND V, U AND ¬V AND B). The two bits reappear after every three rounds. One unedited orbit also admits arbitrarily many simultaneous banks with very large separations. Routing data between them remains open.",
      lean("Crossing/Feedback","Cycle.respond",159)+lean("Crossing/Addresses","Cycle.simultaneous",89)+note("BANK"),
      "<h2>Marker sequence</h2><p>Read the two cells four sites apart. Look for the pair 10.</p>"+
      jumps(s.events.filter(e=>e.id.startsWith("M")).map(e=>[e.tick,e.label,e.value]))];
    case "signed":return [
      "How to read a signed phase",
      "Each signed integer has its own finite patch between the same two periodic backgrounds. Shift the viewpoint one site right each tick. After 384 ticks the whole row encodes the next integer.",
      "The display needs only five cells because every shown value lies between −16 and 15. The underlying orbit has no five-bit limit.",
      "The taps measure distances 4, 8, 9, 12 and 14 to the left of the cut, starting at zero. Compare the next tap with the phase specified by the lower bits. A mismatch sets the next bit. For negative inputs the encoder solves the Rule 30 updates backward using a fixed clock on the right.",
      lean("PhaseMemory","Memory.moves",214)+lean("PhaseBranch","Memory.receives",163)+note("PHASE_MEMORY"),
      "<h2>Physical taps</h2><p>The five cells at each checkpoint determine the integer shown. Select a row to inspect them.</p>"+
      jumps(s.events.map(e=>[e.tick,"Value "+e.value,e.taps.map(i=>e.raw[i]).join("")]))];
    case "seven":return [
      "Two rotations give AND",
      "An active input moves state 0 to 2 and state 2 to 1. A zero input leaves the state alone. Only state 1 among these three sets the final bit of the six-cell packet.",
      "The first answer is at site −2,935 at tick 6,720. The row already contains all the input copies. Repeated answers require no additional input.",
      "Each initial cell is constant, one input, or its complement. The general seven-state compiler uses at most 4ᵈ active slots at depth d. With delays included the slot count N satisfies 3N + 1 ≤ 8^(4ᵈ). Read at tick 672N + 112k and site 5 − 294N − 49k. This two-slot AND has N = 10.",
      lean("SevenFormula","Circuit.and_gate",139)+lean("SevenFormula","Circuit.physical",125)+note("SEVEN"),
      "<h2>Trace the packet</h2><p>The last bit of each six-cell packet carries the answer after the second slot.</p>"+
      jumps(s.events.map(e=>[e.tick,"Site "+e.site,e.raw]))];
    case "actions":return [
      "Programming the read times",
      "Four input cells and a fixed 26-cell clock visit all 8,192 actions available to this moving register. Choose four actions or fewer. One sample per lap shows the cumulative result.",
      "The default alternates a controlled flip of D with a flip of A. After two repetitions D changes exactly when C is 1. The observer selects the sampling times. All intermediate ticks still happen.",
      "In 65,536 ticks the same row visits every legal map. A can toggle by a constant, B by a function of A, C by a function of A and B, and D by one of A, B and C. Two parity constraints leave 13 independent bits. Each hex code contains those bits.",
      lean("ActionTiming","Actions.next",351)+note("ACTIONS"),
      `<h2>Try an action</h2><p>Each example keeps your four input cells. Compare its sample tick.</p><div class="revisit-list">${[
        ["0","Return unchanged"],["1","Flip A"],["6","Flip B"],["78","Flip C"],["1F80","Flip D"],["1000","Flip D if A and C"],["1000/1/1000/1","Flip D if C"]
      ].map(([code,label])=>`<button data-action-code="${code}"><span>${label}</span><b>${code}</b></button>`).join("")}</div>`];
  }
}
export function storageLesson(s){
  if(Object.hasOwn(memoryTitles,s.mode))return memoryLesson(s);
  const [title,a,b,math,links,side]=describe(s);
  return `<section class="card"><h2>${title}</h2><p>${a}</p><p>${b}</p>
    <details><summary>Math and Lean proofs</summary><p>${math}</p>${links}</details>
    </section><section class="card">${side}</section>`;
}
