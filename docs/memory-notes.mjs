import {haltNotes,haltRevision} from "./halt-notes.mjs";
import {controllerTimeline} from "./controller-notes.mjs";
import {monitorTimeline} from "./monitor-notes.mjs";
import {growthNotes,growthTitles,growthRevision} from "./growth-notes.mjs";
import {proof,memoryRevision} from "./research.mjs";

// Caption text describes the format of the controls above the trace.
export const memoryTitles={
  ...growthTitles,
  banks:["A write chooses the next address","Watch a bit move from data to control. Each update to bank X tells bank Y which cell to change next.",
    "Choose 50 or 38 cells. The input bits are S, X0, X1, Y0, Y1 and R. Try a single edit to redirect the second Y write."],
  address:["Write one cell and read it back","A Boolean gate computes an address. The next round changes one memory cell, keeps the other and reads the new bit.",
    "Enter one hex gate from 0 to F. Inputs are A, B, S, M0, M1 and R. Try 8 for AND, 6 for XOR or E for OR."],
  tape:["Route writes through a tape","One result controls the next pair. Every pair is loaded independently and both output cells feed the following gate.",
    "Enter two to eight pairs separated by /. Each pair gives a new A and B. Flip the first write and compare the second pair."],
  flow:["One gate updates a distant register","A gate sends a bit every 52 ticks. It reaches the second register 1,293 ticks after sending. The receiver combines it with its stored bit.",
    "Enter G and H as two bits. Flip only G at tick 3,176 and follow it to the second register."],
  dot:["A count becomes an address","Rule 30 counts the positions where both inputs have a 1. The count decides which bit of a separate array reaches the detector.",
    "Enter data / A / B. Use 1–3 bits for each vector and one extra bit for data. Addresses start at 0."],
  match:["Look up the first match","Find the first position where two strings both have a 1. A fixed detector reports a match and an independent array supplies the bit at that address.",
    "Enter data / A / B with three equal-length binary strings of up to six bits. Addresses start at 0."],
  alarm:["An alarm that keeps ringing","A three-state program ends at a fixed eight-cell detector. Accepting runs ring every 17 ticks forever. Rejected runs stay silent.",
    "Enter up to six instructions. A swaps 0 and 1. B swaps 1 and 2. M sends 0, 1, 2 to 1, 2, 1. The detector accepts state 1."],
  collision:["Find the first shared 1","Two input strings share a detector. The first position containing a 1 in both strings starts a signal that can travel indefinitely.",
    "Enter two equal-length strings of up to six bits separated by /. Try 101000/010111 for a silent run."],
  coupled:["One register controls another","The current value of X selects an operation on Y. Watch a later addition use the bit written by a previous subtraction.",
    "Choose 000 to FFF in hex. The first two input bits give X and the last two give Y. Try 415 for a subtraction followed by an addition."],
  sequence:["Eight cells, sixteen states","A single control site chooses a repeating instruction or a four-step sequence. Each step takes two ticks.",
    "Use control 1 to run through every state, or 0 to hold A and B fixed. Change ABCD to choose any starting state."],
  scale:["A branch at every depth","Four consecutive taps on one growing counter behave like two registers. Move the reader farther along the counter and the branch still works.",
    "Choose the first tap from 0 to 2. Each move doubles the time between samples. The initial row stays the same."],
  nor:["A NOR result becomes a command","A single black cell starts this entire run. One gate writes a bit. Another gate in the same orbit reads it repeatedly.",
    "Compare read 1 or 2. The intervening command has the opposite value. The diagnostic changes one writer output at tick 4,005."],
  choice:["NOR selects a destination","Two pairs of commands start at 11. Each pair gets one update, and the two pairs choose opposite destinations.",
    "Enter 1 or 2 to choose which selector to flip in the diagnostic copy. Both ordinary visits use the same single-cell seed."],
  relay:["A result redirects the next pair","Two NOR gates read a first result. A new pair of commands receives their decision and supplies two more NOR gates.",
    "Use 1 for the first result at tick 803 or 2 for the selector at tick 819. Flip one cell to compare destinations."],
  send:["Send a bit between registers","Two sites eight cells apart hold U and X. Follow NOT X to the receiver and watch U OR X reach the next recurring gate.",
    "Enter U and X as two bits. Try 01. Change the receiving write and watch its effect persist."],
  archive:["Copies that keep computing","A four-cell word becomes three simultaneous copies. Two of them count forward independently while the earlier copy is preserved.",
    "Start the message at 0 or 1. At tick 68 look for three green sites, one in each copy."],
};

export function memoryCaption(s){
  if(s.send)return s.comparison;
  if(!s.flip)return memoryTitles[s.mode][2];
  const [t,j]=s.edit;
  return `Diagnostic copy · One cell at site ${String(j).replace("-","−")} is inverted after tick ${t.toLocaleString("en-US")}. All later cells evolve under Rule 30.`;
}

const notes={
  ...growthNotes,
  banks:[
    "Two decisions per round",
    "The clock alternates between X0 and X1. A 0 just written to X directs the following write to Y0. A 1 directs it to Y1. Each write flips one bit and preserves its neighbor.",
    "The selected Y value then enters R. With 50 cells, compare R at the write and read ticks. A change means the stored bit was 1. Information travels from X through Y to R. All six bits return within eight rounds.",
    "The bank at t + 1 through t + 4 holds Y0, Y1, X0, X1. Every 4,096 ticks X[S] and Y[X[1−S]] toggle. S inverts. After 3,404 more ticks R is XORed with the last Y write. The 38-cell variant takes 2,760 ticks and includes a polarity bit.",
    "TWO_BANKS",["TwoBanksRead","TwoBanks.route",53],["TwoBanksRead","TwoBanks.persistent",118]],
  address:[
    "Where to write",
    "S selects M0 or M1. The circuit flips that bit. A separate cell R later reads exactly that new value. Changing the other memory bit has no effect on the read.",
    "S also receives the result of a two-input gate. The two inputs stay fixed, so the addresses either repeat or alternate. The two-bank circuit takes the next step by using fresh memory as an address.",
    "The selected gate is bit A + 2B of the hex program. S becomes S XOR gate(A,B). The read cell contains its previous value XOR a fixed polarity bit XOR the selected value. All 16 gates work for all 64 input states.",
    "SELECTIVE",["AddressRead","Address.computed",136],["AddressRead","Address.returns",184]],
  tape:[
    "A pass over fresh pairs",
    "First load A and B into two sites. With control 01 the circuit flips B. With 11 it flips A if B is 1. A control ending in 0 leaves both sites alone. The output pair becomes the next control.",
    "Each pair can be set independently and the pass can be arbitrarily long. The next challenge is to feed the changed pairs into another pass over the same tape.",
    "With U,V as control, the new pair is A XOR (U AND V AND B), B XOR ((NOT U) AND V). In the moving frame each pair is 42 cells to the left of its predecessor. Load and write occur at offsets 5 and 28 ticks.",
    "ROUTED_TAPE",["Crossing/BankCarry","Banks.ordinary_targets",46],["Crossing/BankCarry","Banks.long_link",97]],
  flow:[
    "Overlapping signals",
    "The remote receiver gets a new bit while later signals are already on the way. The first signal and the old memory meet eight sites apart. Thirteen ticks later one physical cell holds their XOR.",
    "Changing the outgoing bit alone changes this write. Other copies of the bit can survive elsewhere, so erasing only the last visible output need not erase the next receiver’s memory.",
    "At issue k add 52k to each tick and subtract 24k from each site. The next ordinary pair is NOT G and H XOR G. All four pairs occur.",
    "RECURRENT",["RecurrentFlow","Far.every",16],["RecurrentFlow","Far.test",54]],
  dot:[
    "The address is in the timing",
    "Each pair of ones adds 60 ticks to the travelling signal. During that extra time another memory word reaches the station. The detector runs continuously and requires no knowledge of the count.",
    "When the marker arrives, the chosen bit is at site −110. Its complement at −102 changes into the chosen value 82 ticks later at −20. The following update inverts that value.",
    "For vectors of length n, let T = 3,024n. The first hit is at T + 96(⌊T/20⌋ + 2) + 156k, where k is the integer dot product. Any input length works in the proof. The browser runs up to three pairs.",
    "COLLISION_DOT",["CollisionDot","Dot.lookup",76]],
  match:[
    "Watch one location",
    "The first joint 1 sends a signal that meets the data word at the same index. The words beyond it remain available. When no pair matches, the detector stays silent forever.",
    "Moving along the data string and changing only one bit lets you check which value the station actually read. After the match one Rule 30 gate inverts it.",
    "At tick 12 + 1,248k the detector at sites 12 through 27 reports the first match k. The data bit at site −110 and its complement at −102 start the next transfer. The construction works for any finite length.",
    "COLLISION_MEMORY",["CollisionMemory","Address.lookup",249]],
  alarm:[
    "A permanent readout",
    "The first part of the row runs a three-state machine. Three more packets convert its answer to an accept or reject bit. The receiver uses the length of that program alone.",
    "The detector watches the same sites throughout, including during the computation. The simulator checks every tick through the fifth possible signal. Lean covers the remaining infinite run.",
    "For m packets including the classifier, the accepted signal is exactly 00101011 at sites −6 through 1 on ticks 216m + 21 + 17k. The proof accepts any three-state transition table, starting state and final set.",
    "TRIT_LATCH",["TritProgram","TritLatch.automatic",104],["TritProgram","TritLatch.accepts",114]],
  collision:[
    "Two inputs launch a counter",
    "Each pair can change two disjoint sets of ten sites. Either change alone keeps the row translating. Together they launch a signal that passes the earlier inactive pairs to reach a fixed detector.",
    "A positive run also starts an unbounded process of carries. The data that decides whether to start it is set at initialization.",
    "An active pair at the first shared index k causes the first detector hit at tick 36 + 240k. The marker is 0000100011100001 at sites −4 through 11. Every earlier tick is checked.",
    "COLLISION_CHAIN",["CollisionChain","Chain.first_tick",552]],
  coupled:[
    "A conditional carry",
    "Read X as a two-bit instruction pointer counting down from 3 through 0 and wrapping around. At each step X chooses one of four operations on the two-bit number Y.",
    "With code 415 and both registers initially zero, the first operation subtracts one. Two rounds later an addition reads the 3 that subtraction left in Y. Flipping the low bit of that 3 changes the carry.",
    "The instruction gives one low-bit toggle per value of X and one high-bit toggle per pair of X and the old low bit of Y. That gives 12 independent bits, or 4,096 instructions. The 36 program bits and two spacers return every 1,024 ticks.",
    "COUPLED",["Coupled","CoupledCPU.downstream",216]],
  sequence:[
    "One control bit changes the cycle",
    "The first two bits A and B select the operation. When both are high, C flips. When either is high, the old C is XORed into D. Compare ticks 4 and 6 to see C turn into a control.",
    "With K high and AB starting at 00, every four steps add one to the two-bit value C + 2D. All sixteen assignments appear in 32 ticks. The cell E just to the left of this machine also sees the update.",
    "The raw row at sites t through t + 7 is D C 1 B A 0 0 K. Two ticks later A has toggled by K and B by K AND NOT A. E toggles exactly when C and D agreed. The proof allows any left side and requires a blank right tail.",
    "SEQUENCER",["Sequencer","Sequencer.reread",192]],
  scale:[
    "Read four physical taps",
    "One change to a repeating row starts an unbounded counter. Four consecutive digits can be read as two registers. When X reaches zero, Y loses one modulo four. A bit in Y can also change which way X moves.",
    "Each set of four digits visits all sixteen states. Starting one digit farther away shows the same type of controller running at half speed. Its program is fixed by the orbit.",
    "Begin with tap i. One round takes 384 × 2ⁱ ticks. For i = 0 the taps lie 1, 2, 4 and 6 cells to the left of site t. Calling those bits A, B, D and Z, X = A + 2(1 − D) and Y = B + 2Z. Other depths can use a different decoding.",
    "TAPPED",["TappedCPU","Tapped.physical_match",117]],
  nor:[
    "A 0 with a long lifetime",
    "NOR returns 1 only when both inputs are 0. At tick 4,005 it writes a 0 that the reader will use twice. Between the two reads the reader sees a 1 and gives the opposite answer.",
    "In the comparison, change the first gate’s output just once. The second gate gives a different answer at both selected reads. The ordinary orbit also has such examples with arbitrarily many reads and arbitrarily long delays.",
    "Address j at tick t means site j + t. The first write is at j = −8,008. The gates producing answers at j − 1 use the command at j at ticks 4,009 and 4,037. The observer chooses these addresses and times.",
    "NOR_SWEEPS",["NorCause","Schedule.coverage",108]],
  choice:[
    "One of two commands",
    "Both commands begin at 1. A selector computed by NOR chooses which one becomes 0. Each updated command then enters a separate NOR gate with a second input of 0.",
    "In the ordinary run the first visit changes the left command. The next visit changes the right command in a fresh pair. Try changing one selector to make its two gates exchange answers.",
    "At tick t the left command is at t + j, the right at t + j + 7 and the selector at t + j + 10. The first pairs use j = −2,700 and −3,356. On the unedited single-cell orbit this alternating choice continues indefinitely at new addresses.",
    "NOR_ROUTER",["NorRouting","NorRouter.routed",116]],
  relay:[
    "Data becomes a selector",
    "A first NOR result supplies two commands. The second command feeds a NOR gate whose output chooses which cell in another pair is updated. The new pair then supplies two more gates.",
    "Flip the first result or flip just the later selector. Either change redirects the write, leaving both starting commands intact. Repeating this transfer with fresh pairs still leaves the question of reusing the changed pairs.",
    "In the coordinate j = site − tick the first output is at −1,012 and the selector at −1,033. Read the commands at −1,042 and −1,046 at ticks 835 and 837. These are actual cells on a single orbit starting with one 1.",
    "NOR_HANDOFF",["NorDestination","NorHandoff.handoff",69],["NorRevisit","NorHandoff.growing",144]],
  send:[
    "One circuit supplies the next",
    "The sender inverts X. At tick 8 a receiving cell holds that result. The receiver combines it with U using XOR. A later marker contains U OR X and a gate inverts that marker.",
    "Try setting U to 1. The marker then stays high for both values of X. With U low, changing the receiving cell at tick 8 also changes every later marker in the comparison.",
    "Read the marker at site −1 − 48k on tick 31 + 108k. The following gate returns its inverse two sites farther left four ticks later. The initial row supplies every future command.",
    "ROUTED_WRITES",["Crossing/Readout","Transfer.physical",27]],
  archive:[
    "A growing set of copies",
    "The last cell of 110d stores the bit d. By tick 68 this entire four-cell word appears at three places. The two leftmost copies act as one-bit counters. Jump ahead one tick to see them change together.",
    "The proof works for any finite message and any number of simultaneous copies. Each new copy takes much longer to appear. The ordinary orbit duplicates the live word. Choosing a different word for a later copy still requires intervention.",
    "In general let W be the physical width and T₀ = 0. Waiting another 2^(W + 3Tᵢ) ticks preserves the old copies and creates another one. The simulator uses shorter waits checked directly for the one-bit case.",
    "ARCHIVE",["ArchiveMemory","Bank.grow",86]],
};

function timeline(s) {
  const monitor=controllerTimeline(s)??monitorTimeline(s);
  if(monitor)return monitor;
  if(s.slots){
    return `<h2>Read the three writes</h2><p>Each row follows a single storage path. Select any entry to inspect its tick. ${s.flip?"The first output was reversed after sampling.":"The last column restores the first."}</p>
      <div class="g-board"><div><b>Slot</b><b>D</b><b>F</b><b>G</b><b>End</b></div>
      ${s.slots.map((slot,i)=>`<div><b>${i}</b>${slot.map(e=>`<button data-revisit="${e.tick}" title="${e.label} at tick ${e.tick}">${e.value}</button>`).join("")}</div>`).join("")}</div>`;
  }
  if(s.scans){
    return `<h2>Read two cells at a time</h2><p>00 gives 0, 01 gives 1, 10 gives 2 and 11 gives 3. Choose a pass to follow. Green marks the pair that supplies the digit. Purple marks the four newly added digits.</p>
      <div class="revisit-list">${s.scans.map((word,n)=>`<a href="#circuits?demo=growth&mode=grow&word=${s.word}&state=${n}&t=${n+word.length-1}"><span>Pass ${n}</span><b>${word.length} digits</b><small>t ${n+word.length-1}</small></a>`).join("")}</div>`;
  }
  if(s.records){
    return `<h2>The records in order</h2><p>The first marker separates the input from positions supplied by the background. The later receiver samples appear in the checkpoint strip.</p>
      <div class="revisit-list">${s.records.map(e=>`<button data-revisit="${e.tick}"><span>${e.label}</span><b>${e.value}</b><small>t ${e.tick}</small></button>`).join("")}</div>`;
  }
  if(s.blocks){
    return `<h2>Read the two high bits</h2><p>The first is the complement. The second is the result. ${s.flip?"The change happens after report 1.":"Select a report, then go back one tick to see its complement."}</p>
      <div class="revisit-list">${s.blocks.map(([t,x,a,b],i)=>`<button data-revisit="${t}"><span>Report ${i}</span><b>${a} · ${b}</b><small>t ${t}</small></button>`).join("")}</div>`;
  }
  if(s.writes){
    const banks=s.mode==="banks",tape=s.mode==="tape";
    const headings=banks?["Round","Targets","X · Y"]:tape?["Control","Load","Write"]:["Round","Target","M0 M1"];
    return `<h2>Follow the writes</h2><p>Choose a row to inspect the cells just written. ${s.flip?"The edit happens after the first sample.":"Each result supplies the next step."}</p>
      <div class="store-table"><div>${headings.map(h=>`<span>${h}</span>`).join("")}</div>
      ${s.writes.map((w,i)=>{
        const label=banks?`X${w.x} · Y${w.y}`:tape?w.pair:`M${w.selected}`;
        const out=banks?w.raw.slice(0,2)+" · "+w.raw.slice(2):tape?w.out:w.raw;
        return `<button data-revisit="${w.t}"><b>${tape?w.source:i+1}</b><span>${label}</span><span>${out}</span></button>`;
      }).join("")}</div>`;
  }
  const jumps=s.events.filter((e,i)=>s.events.length<=10||i<5||i>=s.events.length-3);
  return `<h2>Inspect the cells</h2><p>Jump to a sample. Green cells supply the readout. A detector checks its entire window.</p>
    <div class="revisit-list">${jumps.map(e=>`<button data-revisit="${e.tick}"><span>${e.label}</span><b>${e.value}</b><small>t ${e.tick.toLocaleString("en-US")}</small></button>`).join("")}</div>`;
}

export function memoryLesson(s){
  const [title,a,b,math,file,...refs]=notes[s.mode];
  const revision=Object.hasOwn(haltNotes,s.mode)?haltRevision:Object.hasOwn(growthNotes,s.mode)?growthRevision:memoryRevision;
  const links=refs.map(([file,name,line])=>proof(file,name,revision,line)).join("");
  return `<section class="card"><h2>${title}</h2><p>${a}</p><p>${b}</p>
    <details><summary>Math and Lean proofs</summary><p>${math}</p>${links}
    <a class="source" href="https://github.com/skryl/rule30/blob/${revision}/${file}.md">Read the construction →</a></details>
    </section><section class="card">${timeline(s)}</section>`;
}
