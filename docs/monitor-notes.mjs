import {rounds,roundPanel,updateRound} from "./round-view.mjs";
import {renewPanel,updateRenew} from "./balances.mjs";
import {listenerPanel,updateListener} from "./listener.mjs";
import {quadPanel,updateQuad} from "./quad.mjs";
import {duetPanel,updateDuet} from "./duet.mjs";
import {writePanel,updateWriting} from "./write.mjs";
import {scannerPanel,updateScanner} from "./stationary.mjs";
import {minusPanel,updateMinus} from "./subtract.mjs";
import {meetingPanel,updateMeeting} from "./junction-view.mjs";
import {subtractPanel,updateSubtract} from "./count-route.mjs";
import {routePanel,updateRoute} from "./count-route.mjs";
import {countPanel,updateCount} from "./count-view.mjs";
import {setupFlow,updateFlow} from "./flow-view.mjs";
import {panel as circuitPanel,update as circuitUpdate} from "./controller-panel.mjs";
// Short explanations for the eight decision and growing-memory experiments.
export const monitorTitles={
  watch:["Will the word ever stop?","Rule 30 rewrites a growing hexadecimal word. A detector watches sites 0 and 1 at every tick. The first 01 ends the computation.",
    "Enter up to 64 hex digits. Try 71A09 and flip site 47, or compare 12 and 13 leading blocks below. The display covers up to 1,024 ticks."],
  watchgate:["Turn a gate into a stop test","Two input cells decide whether a fixed detector will ever see 01. Every gate has the same reporting time for a positive result.",
    "Choose gate 0 through F and any two input bits. With 7 for NAND, try 10 and then 11. The proof covers every continuation beyond the gate."],
  sensor:["Read the changing row again","A seven-cell sample chooses a branch every 373 ticks. Follow the decision through an AND gate and back to the origin.",
    "Use up to 40 bits. In Latch mode the example first reports at tick 5,228. In Rescan mode each round reads afresh. The two modes have different left backgrounds."],
  fork:["Choose a direction","Four input cells supply a NAND gate. Its answer selects a register moving either left or right. Both branches put a bit back into the next decision.",
    "Try 1111 and 1110. Only site 15 changes in the initial row. The first branch is at tick 44."],
  fresh:["A first write becomes an address","A growing word reaches a new cell at tick 9. Its effect survives every visit to a pair of write targets.",
    "Choose 1 to 8 visits. Flip the bit at site −8 just after tick 9. Compare which target changes between ticks 281 and 307."],
  couple:["A gate creates the next pair","Two bits produce two physical copies. A gate reads the copies and controls both new bits. Beside them, old triples compute in parallel.",
    "Choose the starting pair XY and up to five XYZ triples separated by /. Flip the gate output after tick 21. Compare both new bits at 468."],
  echo:["Program both inputs of the next gate","A NAND result selects one of two pairs. Both selected bits enter the next physical gate. Change the table for any step.",
    "Enter up to eight tables separated by /. The first two bits are the choice for zero, the last two the choice for one. A flip changes the second NAND, or the first if there is only one."],
  boundary:["Read a moving boundary","An input bit chooses a command field. Its answer sets the next bit and changes how far the edge of the word moves.",
    "Enter 1 to 8 repeating commands. Use 0 to clear, 1 to invert, 2 to keep and 3 to set. Try 1 and flip the first marker after tick 2."],
};

export const monitorNotes={
  watch:[
    "When can we know it will never stop?",
    "Every four ticks the circuit tests the lowest hex digit. A 4, 8 or C produces the first 01 four ticks later. On a miss the entire row is the encoding of the next word. A nonzero word has gained one digit.",
    "The word can grow forever. With this exact period-seven left half, the first 01 at sites 0 and 1 must arrive before 4 × 123⁸⁷ ticks or never arrive. This holds for every right half. No encoding in the word alone can use this test to decide universal halting.",
    "Every four ticks the lab reads a score from the row. Along any run that will report, the score must strictly decrease until the first hit. A single failure proves permanent silence. A second test recognizes 30 silent prefixes of twelve bits. Reaching the end of the display alone proves neither outcome.",
    "WATCH_DEADLINE",["WatchBound","Bound.deadline",22],["WatchWitness","Witness.threshold",54],["WatchedTable","Table.correct",192],["WatchedPass","first_iff",102],["WatchedSafe","Locked.stable",55],
    ["WatchedSwitch","Switch.carried",84],["WatchedEpisodes","Episodes.off",57]],
  watchgate:[
    "A permanent yes or no",
    "The program fixes the gate. Sites 16 and 17 are its two operands. A true answer makes the first 01 appear exactly at tick 52. A false answer puts the word in a closed set by tick 20. The detector can never fire from there.",
    "The low digit alternates between 2 and 5 inside the silent set. The word keeps evolving. All sixteen gates make one decision this way. A way to compose general programs in the growing word is still missing.",
    "Read bit A + 2B of the gate number. The selected 52-bit prefix makes this truth-table entry equivalent to eventual detection. Every higher bit can vary independently.",
    "WATCHED",["WatchedGates","Gates.hit",90],["WatchedGates","Gates.sleep",98],["WatchedSafe","suspended",84]],
  sensor:[
    "Read, decide and return",
    "At the start of each round the current cells 1 through 7 determine a bit Q. Six ticks later site 1 holds Q. A stationary detector checks a fixed 380-cell prefix followed by a 1, even between scheduled reads.",
    "A gate combines Q with a mode bit. In Latch mode a first hit forces a hit in every later round. Rescan returns a zero and allows another decision. The evolving right half of the row supplies the next input.",
    "Interpret the seven sites low bit first. Q is zero exactly for 19, 37, 51, 69, 83, 101 and 115. Only ticks 373n + 6 can match the detector. An exact recurrence for the full right half-row is known. Its ability to run universal programs is open.",
    "SENSOR_ORBIT",["SensorOrbit","Ready.paths",42],["SensorAlarm","Ready.reports",105],["SensorWords","Ready.words",95]],
  fork:[
    "Two paths on one timetable",
    "On zero a register moves from −7 to −13 in ten ticks. On one another register moves from 1 to 2. At the end of either path an incoming register at −13 contains the complement of the selector.",
    "The short program shown here alternates at every visit. Other programs can run a finite list of gates before branching again. Neither path gives the machine a growing work tape by itself.",
    "The first selector is NAND of four raw cells. The two path codes in the twelve cells from −6 to 5 are 3,671 and 3,526, low bit first. With radius zero and no extra gates the return takes 333 ticks.",
    "FORK_LOOP",["ForkSelector","Mid.path",150],["ForkLoop","routes",117]],
  fresh:[
    "Where the new bit goes",
    "The shortest word describing how the orbit differs from its periodic background grows beyond every fixed length. The first pass turns digit 2 into 231333113. Site −8 at tick 9 is a first change relative to that background.",
    "On this very orbit a moving address X later chooses between Y and T. Restoring that one site to background in a comparison run reverses every later destination. The proof also connects first changes to recurring gates at unboundedly many positions.",
    "At ticks 168 + 256k read A, X, Y, T from sites t − 16 to t − 19. One round sends A, X, Y to NOT A, X, Y XOR A XOR X. We still need a programmable way for retained results to control future expansion.",
    "FRESH_STORAGE",["FreshGrowth","Fresh.grows",116],["FreshNetwork","Fresh.network",87],["FreshNetwork","Path.used",109],["FreshDemo","Demo.routes",254]],
  couple:[
    "Two kinds of storage",
    "Each old triple XORs (NOT X) AND Y into Z at a common delay of 37 ticks. At the same time an advancing pair runs a NOR and two copying gates. The next computation uses both actual copies.",
    "The new pair is G and NOT G, where G is (NOT X) AND Y. After the first decision the pairs alternate. The old triples still need a way to choose the next pair.",
    "The replay shows nearby contacts 468 ticks apart. On this seed much longer return times let all old triples and all pairs so far be read together. The first interval of that schedule exceeds 2 to the power 36,000.",
    "COUPLED_READ",["RecurrentCoupleRun","causal",75],["RecurrentCoupleDense","all_dense",89],["RecurrentCoupleDense","schedule",159]],
  echo:[
    "A choice of two pairs",
    "An instruction such as 0111 means choose 01 when NAND is zero and 11 when NAND is one. The selected pair arrives 75 ticks later, 45 sites to the left.",
    "Both bits of the next input can change. Only one bit of independent state crosses the boundary between instructions. A separate periodic program visits all four codes in an eight-gate loop.",
    "The replay uses the finite prefix needed for the program. At tick 5 of a step the two low sites hold the NAND result and the old data bit. A sender extracts the first value at tick 17. The preloaded destination is overwritten by tick 75.",
    "ECHO_PATH",["Crossing/EchoPhysical","Path.measured",72],["Crossing/EchoBranch","Path.forced",95],["Crossing/EchoOrbit","Orbit.growing",141]],
  boundary:[
    "Measure the last changed digit",
    "A repeated command has two fields. The low field gives the answer for input zero and the high field for one. The machine retains both choices in the consumed prefix.",
    "After the first step the last digit differing from the periodic continuation carries the register. It advances 224, 228 or 232 digits. For the repeating inverter, a single edit moves every later boundary by four digits.",
    "At step k the cut n is 2 + 228k and the marker is at tick 2 + 312k. For k positive the last mismatch is j = n − 4X. Its next index is j + 228 + 4X − 4Y. Only the bit X feeds the decision. The archived prefix cannot yet choose commands.",
    "PACKET_DIAGONAL",["PacketFactor","program",44],["PacketMotion","Frame.motion",44],["PacketEdit","persistent",65],["PacketArchive","record",74]],
};


const jumps=(title,text,items)=>`<h2>${title}</h2><p>${text}</p>
  <div class="revisit-list">${items.map(([t,name,value])=>`<button data-revisit="${t}"><span>${name}</span><b>${value}</b><small>t ${t.toLocaleString("en-US")}</small></button>`).join("")}</div>`;

export function monitorTimeline(s){
  if(s.mode==="watch"){
    const links=[
      ["71A09",240,"First match","01"],
      ["71A09",140,"Change site 47","Silent",true],
      ["88AA2",20,"Follow site 13","Site 33"],
      ["88AA2",108,"Bit starts at 1","01"],
      ["882A2",72,"Bit starts at 0","Silent"],
      ["52",0,"Start in the silent set","Silent"],
      ["7A55B613D8377713B264C993264C993264C99",580,"12 blocks","01",false,"First hit"],
      ["3D2ADB09EC1BBB89D93264C993264C993264C99",604,"13 blocks","Silent",false,"Score holds"]
    ];
    return `<h2>Compare the outcomes</h2><p>One bit separates 88AA2 and 882A2. At tick 20 the two rows differ only at site 33, twelve cells beyond their initial patches. The bit returns to site 13 at tick 56.</p>
      <p>In the last two runs the same data follows 12 or 13 copies of 0100110. One extra block turns a first hit at tick 580 into permanent silence. At tick 604 the score stops decreasing.</p>
      <div class="revisit-list">${links.map(([w,t,name,v,flip,label])=>`<a href="#circuits?demo=growth&mode=watch&word=${w}${flip?"&flip=1":""}&t=${t}"><span>${name}</span><b>${label??w}</b><small>${v} · ${t}</small></a>`).join("")}</div>`;
  }
  if(s.mode==="watchgate")return `<h2>Four possible inputs</h2><p>Choose a row to run the complete circuit. The table shows the expected result for this opcode.</p>
    <div class="revisit-list">${["00","01","10","11"].map((ab,i)=>{
      const hit=(parseInt(s.word,16)>>(+ab[0]+2*ab[1]))&1;
      return `<a href="#circuits?demo=growth&mode=watchgate&word=${s.word}&state=${i}&t=52"><span>A = ${ab[0]} · B = ${ab[1]}</span><b>${hit}</b><small>${hit?"01 at tick 52":"Silent"}</small></a>`;
    }).join("")}</div>`;
  if(s.mode==="sensor")return jumps("Twenty decisions","The seven bits appear in physical order. Choose a round to inspect its result six ticks later.",
    s.visits.map(({t,raw,q},i)=>[t+6,"Round "+i,raw+" → "+q]));
  if(s.mode==="fresh")return jumps("Inspect the destination","Read X at the chosen visit. The next checkpoint shows the change in Y or T.",
    s.rounds.map(({t,address,changed},i)=>[t+113,"Visit "+(i+1),address+" → "+changed]));
  if(s.mode==="boundary")return jumps("Cut and boundary","Compare the command cut on the left with the last nonperiodic digit on the right. The register explains their four-digit offset.",
    s.edges.slice(1).map(({j,n,t,reg})=>[t,"X = "+reg,n+" · "+j]));
  if(s.mode==="echo")return jumps("The chosen pairs","Read the two inputs, the selector after any edit and the two inputs it supplies to the next gate.",
    s.routes.map(({t,pair,q,next},i)=>[t+17,"Table "+i,pair+" · "+q+" → "+next]));
  if(s.mode==="couple")return jumps("Old gates in parallel","At tick 37 the viewer centers on the first result. All the other results below come from the same physical row.",
    s.oldTargets.map(({j,bits,out})=>[37,"Site "+(j+53),bits+" → "+out]));
  if(s.mode==="fork")return jumps("Four path choices","Each selection uses the same two path codes. The next selector is the complement of the last one.",
    s.events.filter(e=>e.id==="B").map((e,i)=>[e.tick,"Branch "+(i+1),e.label]));
}

// Keep the byte buttons mounted during playback, including keyboard focus.
export function livePanel(s) {
  if(s.renew)return renewPanel();
  if(s.listener)return listenerPanel(s);
  if(rounds.has(s.mode))return roundPanel(s);
  if(s.quad)return quadPanel(s);
  if(s.duet)return duetPanel(s);
  if(s.writing)return writePanel(s);
  if(s.scanner)return scannerPanel(s);
  if(s.minus)return minusPanel(s);
  if(s.meeting)return meetingPanel(s);
  if(s.digits)return subtractPanel(s);
  if(s.route)return routePanel(s);
  if(s.counts)return countPanel(s);
  if(s.flow)return setupFlow(s);
  if(s.bank||s.samples)return circuitPanel(s);
  const watch=!!s.passes,steps=watch?s.passes:s.visits;
  return `<div class="row spread"><h3>${watch?"Sites 0 and 1 <b></b>":"Detector history"}</h3><span></span></div>
    <div class="byte-grid ${watch?"":"sensor-grid"}">${steps.map(({t},i)=>{
      const when=t+(watch?0:6),label=`${watch?"Pass":"Round"} ${i} · Tick ${when}`;
      return `<button data-pass="${when}" title="${label}" aria-label="${label}"></button>`;
    }).join("")}</div>
    <small>${watch?"Low byte every four ticks · Choose any byte to inspect its pass":"One sample every 373 ticks · Choose a result to inspect its round"}</small>`;
}

// The detector state never depends on a later matching tick.
export function updateLive(panel,s,t) {
  if(s.renew)return updateRenew(panel,s,t);
  if(s.listener)return updateListener(panel,s,t);
  if(rounds.has(s.mode))return updateRound(panel,s,t);
  if(s.quad)return updateQuad(panel,s,t);
  if(s.duet)return updateDuet(panel,s,t);
  if(s.writing)return updateWriting(panel,s,t);
  if(s.scanner)return updateScanner(panel,s,t);
  if(s.minus)return updateMinus(panel,s,t);
  if(s.meeting)return updateMeeting(panel,s,t);
  if(s.digits)return updateSubtract(panel,s,t);
  if(s.route)return updateRoute(panel,s,t);
  if(s.counts)return updateCount(panel,s,t);
  if(s.flow)return updateFlow(panel,s,t);
  if(s.bank||s.samples)return circuitUpdate(panel,s,t);
  const status=panel.querySelector(".row span");
  if(s.passes){
    panel.querySelector("b").textContent=s.read(t,0,2);
    status.textContent=s.first!==null&&t>=s.first?"First match at tick "+s.first:
      s.locked!==null&&t>=s.locked?"Silent forever from tick "+s.locked:
      s.stalled!==null&&t>=s.stalled?"Silence proved at tick "+s.stalled:
      t===s.end?"No match in view":"Watching";
  }else{
    const n=s.hits.filter(x=>x<=t).length;
    status.textContent=n+(n===1?" report":" reports");
  }
  const steps=s.passes??s.visits;
  panel.querySelectorAll("[data-pass]").forEach((button,i)=>{
    const k=+button.dataset.pass,{byte,marked,q}=steps[i];
    const live=t>=k,shown=live?String(byte??q):s.passes?"··":"·";
    if(button.textContent!==shown){
      button.textContent=shown;
      button.setAttribute("aria-label",button.title+(live?" · "+shown:""));
      button.classList.toggle("read",live);
      button.classList.toggle("marked",live&&!!(marked??q));
    }
    const active=live&&t<k+(s.passes?4:373)?"step":"false";
    if(button.getAttribute("aria-current")!==active)button.setAttribute("aria-current",active);
  });
}
