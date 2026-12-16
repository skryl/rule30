import {$,$$,icon,Player,stage,controls} from "./player.mjs";
import {twoCounter,counterModes,instructions} from "./two-counter-engine.mjs";
import {beatOps,beatEdits,beatMax} from "./two-counter-beat.mjs";
import {foldOps,foldEdits,foldMax,fixedEdits} from "./two-counter-fold.mjs";
import {returnEdits,returnMax,returnOps} from "./two-counter-return.mjs";
import {nineOptions,nineMax,nineDefault,nineValid} from "./two-counter-nine.mjs";
import {counterRevision} from "./two-counter-notes.mjs";
import {proof} from "./research.mjs";

const integer=(v,fallback)=>/^\d{1,5}$/.test(v)&&Number(v)<=65535?Number(v):fallback;
const digits=value=>[...value].map(bit=>`<b>${bit}</b>`).join("");
const seek=(t,label)=>`<button type="button" class="jump" data-count-t="${t}"><span>${label}</span><b>t ${t}</b>${icon("right",14)}</button>`;

function returnDetails(s){
  const more=s.x>s.y,transfer=s.x>s.y+1;
  const firstDrain=s.records.find(r=>r.pc==="drain");
  return `<section class="card">
      <h2>Cancel, transfer and count down</h2>
      <p>The first loop subtracts one from each nonzero counter. If X runs out first or both reach zero together, the last Y test leads to HALT. Otherwise, the next loop adds one to Y for every other unit left in X, starting with the first. The final loop spends the new Y.</p>
      <div class="jumps">${seek(0,"Start")}
        ${seek(512*Math.min(s.x,s.y),"Leave the first loop")}
        ${more?seek(firstDrain.t,"Read Y = "+firstDrain.y):""}
        ${seek(s.end,"First 1101")}</div>
      <p>The first match occurs at tick <b>${s.end}</b>. ${s.edit==="drain"?"The edit forced the last loop to exit early.":s.x<s.y?"X was smaller. The delay is 512X + 11.":"X was at least Y. The delay is 512X + 73."} The detector always reads sites 9–12.</p>
      ${proof("DoubleRelayReturnMotion","Return.timing",counterRevision,109)}
    </section>
    <section class="card">
      <h2>Two ways to change the run</h2>
      <p>Try X = 4 and Y = 1. Moving the two remaining X units into Y at tick 768 starts the countdown at three instead of two. It starts earlier and ends at the same tick. Forcing Y to zero at the first countdown test brings the report forward by 768 ticks.</p>
      <p>${transfer?"At tick "+s.transfer+", site 276 can shorten X. ":"Use X ≥ Y + 2 to move units. "}${more?"At tick "+s.drain+", site −48 can zero Y.":"Use X > Y for a countdown."} The camera centers on the purple cell at a test. The diagram shows the bit before a flip. The table reads the edited row and its successors.</p>
      <details><summary>What does the reader know?</summary>
        <p>Each line comes from the current row. The reader measures marker distances from a striped background and fixed sites. The browser uses capacity 6. The Lean proof applies to arbitrary natural inputs with capacity at least X. Both operands are encoded twice. This particular program always halts.</p>
        ${proof("DoubleRelayReturnEdit","Ride.redistribute",counterRevision,53)}
        ${proof("DoubleRelayReturnZero","Down.intervene",counterRevision,59)}
      </details>
      <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
    </section>`;
}

function returnPanel(s){
  const edit=(key,label)=>`<button type="button" class="outline" data-count-edit="${key}"
    aria-pressed="${s.edit===key}">${label}</button>`;
  return `<h3>${s.flip?"Edited copy · site "+s.flip[1]:"Change a single cell"}</h3>
    <p id="count-sample"></p>
    <div class="row">${s.x>s.y+1?edit("transfer","Move X to Y"):""}
      ${s.x>s.y?edit("drain","Zero Y"):""}
      ${s.flip?'<button type="button" class="count-reset" data-count-edit="none">Reset</button>':""}
      ${s.x<=s.y+1?'<button type="button" class="outline" data-count-example>Load 4, 1</button>':""}</div>`;
}

function serialLesson(s){
  return `<h3>Listen for the next digit</h3>
    <p>Read the gate, then sample one cell eleven sites west. The first six readings that fit <code>a1b001</code> give the digit. Its high bit is a XOR b and its low bit is 1 − b. The next tick opens a new gate nine sites west of the old one.</p>
    <div class="jumps">${seek(12,"First digit")}${seek(13,"Next gate")}${seek(s.T+1,"Confirm the key")}</div>
    <p>A high immediately after a gate ends the tape. This one-cell reader times the instruction list. The register values use a wider view of each opening.</p>
    ${proof("DoubleRelayPulseSerialRead","Serial.read",counterRevision,49)}
    ${proof("DoubleRelayPulseSerialEdit","Serial.edited",counterRevision,32)}`;
}

function serialReport(s,t){
  const a=s.serial[t];
  const cells=$("#count-bits");
  cells.innerHTML=digits((a?.window??"").padStart(6,"·"));
  cells.classList.toggle("matched",!!a?.hit);
  $("#count-probe").textContent=!a?"Key confirmed at tick "+(s.T+1):
    "Site "+a.j+" · "+(a.done?"Key confirmed":a.gate?"Gate "+a.b:
      a.hit?"Digit "+a.last:"Listening");
}

function foldDetails(s){
  const pass=s.writes.map((w,i)=>{
    const r=s.records[(w.t+2)/13];
    return seek(w.t,"Write "+(i+1)+" · "+w.sent+" → ("+r.x+", "+r.y+")");
  });
  return `<section class="card">
    <h2>Pass a bit between two counters</h2>
    <p>Drain Y, adding one to X for every group of four. The last two bits of Y decide whether the next Y starts at zero or one. Now empty X, adding two to Y per unit. Repeat until X is zero after the drain.</p>
    <div class="jumps">${seek(0,"Start")}${pass.join("")}${seek(s.T,"Read the final label")}${seek(s.end,"Check site 2")}</div>
    <p>Each write above shows the bit sent and the registers two ticks later. The instruction list reads the actual row every 13 ticks. At tick ${s.T} the row reaches ${s.records.at(-1).pc==="halt"?"HALT":"an infinite loop"}. Site 2 reports with two consecutive lows, ending at tick ${s.end} if the run halts.</p>
    ${proof("DoubleRelayFoldRead","Fold.trace",counterRevision,73)}
    ${proof("DoubleRelayFoldLoop","Fold.propagate",counterRevision,49)}
    ${serialLesson(s)}
  </section>
  <section class="card">
    <h2>Change a later pass</h2>
    <p>Try X = 3, Y = 9. The four writes are 1, 0, 0, 1. Flip the second at tick 713. The first write stays put, the others become 1, 1, 0 and the report disappears. Each flip starts a fresh copy. The display shows the cell before the change.</p>
    <p>With X = 0, the unedited machine halts exactly when Y has an odd number of ones in binary. This is the Thue–Morse sequence. No fixed period works even after discarding a finite beginning.</p>
    <details><summary>Which values are prepared?</summary><p>The ${s.seed.data.length.toLocaleString("en-US")}-cell patch includes the upper block sizes for each transfer. Each new low bit comes from the preceding pass. The browser accepts 0–9 in each register. The proofs apply to all natural inputs of this fixed program.</p>
    ${proof("DoubleRelayFoldLoop","Fold.later",counterRevision,92)}
    ${proof("DoubleRelayFoldInput","Fold.irregular",counterRevision,106)}</details>
    <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
  </section>`;
}

function fixedDetails(s){
  const bits=n=>n.toString(2).padStart(2,"0");
  const entries=s.writes.map((w,i)=>`
    <h3>Slot ${i+1} · site ${w.site}${w.active?"":" · padding"}</h3>
    <div class="jumps">${seek(w.open,"Read "+w.input)}
      ${seek(w.t,"Send "+w.sent)}${seek(w.returnTick,"Read back "+s.cell(w.returnTick,w.site))}</div>`).join("");
  return `<section class="card">
    <h2>Overwrite the input bit</h2>
    <p>Write each counter with two bits. X = <code>${bits(s.x)}</code> and Y = <code>${bits(s.y)}</code> form <code>${bits(s.x)}${bits(s.y)}</code>. The rightmost bit starts the transfer. Read the other three from right to left.</p>
    <p>Each slot combines its input with the incoming bit by XOR. Two ticks after the sign is sent, the result occupies the input’s original site. Track it over all 26 ticks.</p>
    ${entries}
    ${proof("DoubleRelayFixedContact","Fixed.overwrite",counterRevision,69)}
    ${serialLesson(s)}
  </section>
  <section class="card">
    <h2>Follow one changed bit</h2>
    <p>Try X = 3, Y = 1. Site 6689 holds 1 at tick 559 and 0 at tick 585. Flip the second sign at tick 583 to leave a 1 there instead. The next write changes too, and site 2 keeps its rhythm.</p>
    <div class="jumps">${seek(0,"Start")}${seek(s.T,"Final label")}${seek(s.end,"Compare site 2")}</div>
    <p>The ordinary run halts when the four input bits contain an odd number of ones. On all 16 inputs the layout and timing stay fixed. A missing high, when present, occurs at tick ${s.end}.</p>
    <details><summary>Which steps execute?</summary>
      <p>The program uses the same 21 labels as repeated transfers. Only active groups advance its registers. Padding holds space for leading zeros. Flipping a sign in padding tests the detector after the active passes. The instruction list skips the waits.</p>
      ${proof("DoubleRelayFixedInput","Fixed.pair",counterRevision,50)}
      ${proof("DoubleRelayFixedLoop","Fixed.intervention",counterRevision,97)}
    </details>
    <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
  </section>`;
}

function fixedReport(s,t){
  beatReport(s,t);
  if(t>s.T)return;
  const w=s.writes.find(w=>w.t===t||w.open===t||w.returnTick===t);
  const text=$("#count-sample");
  if(w){
    if(t===w.open)text.textContent=`Site ${w.site} reads ${w.input}. Incoming bit ${w.incoming}.`;
    else if(t===w.t)text.textContent=`Site ${w.j} reads ${w.sign}. ${w.name===s.edit?"Flipped to "+w.sent+".":"Sent unchanged."}`;
    else text.textContent=`Site ${w.site} now reads ${s.cell(t,w.site)} after 26 ticks.`;
    return;
  }
  const r=s.records.findLast(r=>r.t<=t);
  text.textContent=r&&t-r.t<13?`Label ${r.pc} · X = ${r.x}, Y = ${r.y}.`:
    "Waiting for the next active instruction.";
}

function foldPanel(s){
  return `<h3>Flip one write</h3><p id="count-sample"></p>
    <div class="row">${s.writes.map((w,i)=>`<button type="button" class="outline" data-count-edit="${w.name}"
      aria-label="Flip write ${i+1}, sending ${1-w.sign}" aria-pressed="${w.name===s.edit}">${i+1} · ${w.sent}</button>`).join("")}
      ${s.flip?'<button type="button" class="count-reset" data-count-edit="none">Reset</button>':""}</div>`;
}

function foldReport(s,t){
  beatReport(s,t);
  const w=s.writes.find(w=>w.t===t),r=s.records.findLast(r=>r.t<=t);
  if(t<=s.T)$("#count-sample").textContent=w?
    `Site ${w.j} reads ${w.sign}. ${w.name===s.edit?"Flipped to "+w.sent+".":"Sent unchanged."}`:
    `Instruction ${r.t/13+1} · ${r.pc} at site ${r.site}. Each button shows the write number and bit sent.`;
  if(t===s.end)$("#count-sample").textContent=s.loss?
    "Site 2 missed a high. The last write sent 1.":"The last write sent 0. Site 2 keeps the 11-tick rhythm.";
}

function beatDetails(s){
  return `<section class="card">
      <h2>Count down to one missing bit</h2>
      <p>Site 2 repeats <code>01111011111</code> until a high bit goes missing. Compare the first and last bits of the 12-sample strip. A first disagreement is also the first time the site has been zero twice in a row.</p>
      <div class="jumps">${seek(s.y,"Read the last Y label")}
        ${seek(s.T,"Check the final borrow")}
        ${seek(s.end-11,"Earlier high")}
        ${seek(s.end,"Compare site 2")}</div>
      <p>On ordinary inputs the detector breaks its rhythm exactly when X starts at zero and Y is even. Every other input gives the same infinite 11-tick pattern. For X = 0 and Y = 2 the first missing high is at tick 512. Its date alone gives back both starting counters.</p>
      ${proof("DoubleRelayWatchBeat","Window.firstLost",counterRevision,28)}
      ${proof("DoubleRelayWatchBeat","Window.decoded",counterRevision,74)}
    </section>
    <section class="card">
      <h2>Interrupt a live signal</h2>
      <p>Two labels alternate while Y counts down, one tick per unit. At tick ${s.y} the bit at site ${s.station-1} chooses whether X is tested. At tick ${s.y+12} the low digit sends a borrow to the next position. At tick ${s.T} the final borrow at site ${s.pin} drives the receiver.</p>
      <p>Each edit starts a new copy. The purple cell shows its original value. The instruction table includes the edited label. For a borrow edit it ends before that write. The clock still uses every earlier sample.</p>
      <details><summary>What is fixed?</summary><p>The browser accepts 0–31 in each register. This patch has ${s.seed.data.length} cells between a 143-cell period and a blank right side. The detector watches only site 2. The proof covers arbitrary natural inputs. Decoding the input from a hit requires an unedited run.</p>
        ${proof("DoubleRelayWatchColumnSwitch","Rig.select",counterRevision,76)}
        ${proof("DoubleRelayWatchColumnBorrow","Rig.signEdit",counterRevision,70)}
        ${proof("DoubleRelayWatchColumnHistory","Rig.pinEdit",counterRevision,69)}
      </details>
      <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
    </section>`;
}

function beatPanel(s){
  return `<h3>${s.flip?"Edited copy · site "+s.flip[1]:"Change a single cell"}</h3>
    <p id="count-sample"></p>
    <div class="row">${[["pc","Label"],["sign","Low borrow"],["pin","Final bit"]].map(([key,label])=>
      `<button type="button" class="outline" data-count-edit="${key}" aria-pressed="${s.edit===key}">${label}</button>`).join("")}
    ${s.flip?'<button type="button" class="count-reset" data-count-edit="none">Reset</button>':""}</div>`;
}

function beatReport(s,t){
  const strip=s.column.slice(Math.max(t-11,0),t+1).padStart(12,"·");
  $("#count-strip").innerHTML=digits(strip);
  $("#count-strip").classList.toggle("lost",s.loss===t);
  $("#count-now").textContent="Tick "+t+" · site 2";
  $("#count-status").textContent=s.loss===t?"Missing high":t===s.end?"Silent forever":"Waiting";
  const edit=Object.values(s.edits).find(([u])=>u===t);
  $("#count-sample").textContent=t===s.end?
    s.decoded!=null?"Decoded from timing · X = 0, Y = "+s.decoded:
    s.loss===null?"The 11-tick rhythm continues forever.":"The edited copy reports at tick "+s.loss+".":
    edit?`Site ${edit[1]} reads ${s.cell(t,edit[1])}.${s.flip?.[0]===t?" Flipped on this copy.":""}`:
    t<11?"Collecting the first 11 samples.":`Site 2 reads ${strip[11]}, matching tick ${t-11}.`;
}

function scrollRecords(){
  const cur=$('.count-list [aria-current="true"]'),list=$(".count-list");
  const a=cur.getBoundingClientRect(),b=list.getBoundingClientRect();
  if(a.top<b.top||a.bottom>b.bottom)list.scrollTop+=a.top-b.top-list.clientHeight/2+a.height/2;
}

function returnReport(s,t){
  const pin=s.marks.get(t);
  $("#count-sample").textContent=s.flip?.[0]===t?
    `Tick ${t} · site ${pin} changes from ${s.cell(t,pin)} to ${1-s.cell(t,pin)}.`:
    pin===276?"The eastern marker can move here. The western sum stays fixed.":
    pin===-48?`Site −48 reads ${s.cell(t,-48)}. The countdown ${s.cell(t,-48)?"continues":"ends"}.`:
    s.x<=s.y?"No transfer on this input. Try a larger X.":`Countdown starts at tick ${s.records.find(r=>r.pc==="drain").t}.`;
}

function nineReport(s,t){
  const r=s.sample(t);
  $("#count-now").textContent=(t===r.t?"Reading":"Last read")+" · tick "+r.t;
  $("#count-status").textContent="X = "+r.x+" · Y = "+r.y;
  $("#count-window").innerHTML=digits(r.bits);
  $("#count-window").classList.toggle("matched",r.t===t);
  $("#count-sites").textContent="Sites "+r.sites.join(", ");
  $("#count-sample").textContent=r.t===0?"The four input cells hold the low and high bits of X, then Y.":
    "Packet "+r.packet+" at origin "+r.origin+". "+(r.t===s.end?"Program complete.":"Next read at tick "+(r.t+559)+".");
  for(const button of $$("[data-count-record]"))
    button.setAttribute("aria-current",String(+button.dataset.countRecord===r.t));
  if(r.t)scrollRecords();
}

function nineMonitor(s){
  const ops=s.program.split(",");
  return `<div class="count-window">
      <div class="row spread"><h3 id="count-now"></h3><strong id="count-status"></strong></div>
      <div class="row"><div class="count-digits" id="count-window"></div><span id="count-sites"></span></div>
      <p id="count-sample"></p>
    </div>
    <div class="count-records count-registers">
      <h3>Measured register values</h3>
      <div class="count-record minor"><span>Tick</span><span>Instruction</span><span>X</span><span>Y</span></div>
      <div class="count-list">${s.records.map(r=>`<button type="button" class="count-record" data-count-record="${r.t}" data-count-t="${r.t}">
        <span>${r.t}</span><span>${nineOptions[r.op]??"Load"}</span><span>${r.x}</span><span>${r.y}</span></button>`).join("")}</div>
    </div>
    <div class="count-compare">
      <div class="row spread"><h3>Program · ${ops.length} / ${nineMax}</h3><button type="button" class="count-reset" data-nine="reset">Example</button></div>
      <div class="nine-editor">${ops.map((op,i)=>`<label><span>${i+1}</span><select data-nine-line="${i}" aria-label="Instruction ${i+1}">
        ${Object.entries(nineOptions).filter(([key])=>key!=="idle.Y"||op==="idle.Y").map(([key,name])=>`<option value="${key}"${key===op?" selected":""}>${name}</option>`).join("")}
        </select></label>`).join("")}</div>
      <div class="row"><button type="button" class="outline" data-nine="add" ${ops.length>=nineMax?"disabled":""}>Add step</button>
        <button type="button" class="outline" data-nine="remove" ${ops.length<=1?"disabled":""}>Remove last</button></div>
    </div>`;
}

function nineDetails(s){
  return `<section class="card">
      <h2>Move two units from X to Y</h2>
      <p>Set X = 2, Y = 0 and try the example. A move spends one X and adds one Y when X is positive. Two moves give (0, 2). The next instruction tests X. Since X is zero, Y increases and wraps to zero.</p>
      <div class="jumps"><button class="jump" type="button" data-nine="example"><span>Load the example</span>${icon("right",14)}</button>
        ${seek(0,"Inspect the four input bits")}${seek(39,"Read the first packet")}${seek(s.end,"Read the output")}</div>
      <p>The purple cells at tick zero are sites 2 and 5 for X, 7 and 4 for Y. Change either register and press Load. Every other initial cell stays the same for a fixed program.</p>
      ${proof("TwoNinePortRun","Port.common",counterRevision,32)}
    </section>
    <section class="card">
      <h2>Which cells give the answer?</h2>
      <p>Each instruction takes 559 ticks and moves the register 258 sites west. The green cells at offsets 4, 5, 8 and 9 identify one of nine packets. Choose a row in the table to inspect those cells.</p>
      <details><summary>How the instructions work</summary>
        <p>Both registers hold 0, 1 or 2. Increment and subtract wrap. Decrement stops at zero. Branch decrements a positive register or increments the other at zero. An addition stores the remainder modulo three in the first register and the carry in the other. Count treats the pair as a single number modulo nine.</p>
        <p>Changing an instruction builds a new starting row. Rule 30 then runs without edits. The browser shows up to eight steps. The proof also covers indefinitely repeating programs. The registers stay bounded and the next instruction is set in advance.</p>
        ${proof("TwoNinePortProgram","Fast.finite",counterRevision,60)}
      </details>
      ${proof("TwoNinePortProgram","Fast.read",counterRevision,46)}
      <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
    </section>`;
}

function report(s,t){
  if(s.mode==="nine")return nineReport(s,t);
  const word=s.window(t);
  $("#count-window").innerHTML=digits(word);
  $("#count-window").classList.toggle("matched",word===s.pattern);
  $("#count-status").textContent=word===s.pattern?"Match now":
    s.hits[0]<t?`Hit at ${s.hits[0]}`:s.mode!=="return"&&t>s.turn?"Silent forever":"No hit yet";
  $("#count-now").textContent=`Tick ${t} · sites ${s.site}–${s.site+s.pattern.length-1}`;
  const sample=s.records.findLast(r=>r.t<=t);
  for(const button of $$("[data-count-record]"))
    button.setAttribute("aria-current",String(+button.dataset.countRecord===sample?.t));
  if(["return","beat","fold","fixed"].includes(s.mode)&&sample)scrollRecords();
  if(s.serial)serialReport(s,t);
  if(s.mode==="fixed")return fixedReport(s,t);
  if(s.mode==="fold")return foldReport(s,t);
  if(s.mode==="beat")return beatReport(s,t);
  if(s.mode==="return")return returnReport(s,t);
  $("#count-sample").textContent=t<s.turn?"The two signals are still forming.":
    t===s.turn?`Read X zero = ${s.controls[0]} and Y positive = ${s.controls[1]}.`:
    `The gate received ${s.sent.join("")}. Site ${s.site+s.pattern.length-1} became ${s.cell(s.turn+1,s.site+s.pattern.length-1)}.`;
}

function monitor(s){
  if(s.mode==="nine")return nineMonitor(s);
  const edit=(key,label)=>`<button type="button" class="outline" data-count-edit="${key}"
    aria-pressed="${s.edit.includes(key)}">Flip ${label}</button>`;
  return `<div class="count-window">
      <div class="row spread"><h3 id="count-now"></h3><strong id="count-status"></strong></div>
      <div class="row"><div class="count-digits" id="count-window"></div>
        <span>Target <code>${s.pattern}</code></span></div>
      ${s.mode==="beat"||s.mode==="fold"||s.mode==="fixed"?'<div id="count-strip" aria-label="Last twelve samples at site two"></div>':""}
      ${s.serial?`<div class="count-serial"><h3>Moving probe</h3><span id="count-probe"></span>
        <div class="row"><div id="count-bits" class="count-digits" aria-label="Six samples at the probe"></div>
          <span>Seek <code>a1b001</code></span></div></div>`:""}
    </div>
    <div class="count-records">
      <h3>Decoded instructions</h3>
      <div class="count-record minor"><span>Tick</span><span>Label · operation</span><span>X</span><span>Y</span></div>
      <div class="count-list">${s.records.map(r=>`<button type="button" class="count-record" data-count-record="${r.t}" data-count-t="${r.t}">
        <span>${r.t}</span><span>${r.pc} · ${s.mode==="fold"||s.mode==="fixed"?foldOps[r.pc]:s.mode==="return"?returnOps[r.pc]:s.mode==="beat"?beatOps[r.pc]:instructions[r.pc]}</span><span>${r.x}</span><span>${r.y}</span></button>`).join("")}</div>
    </div>
    <div class="count-compare">
      ${s.mode==="fold"||s.mode==="fixed"?foldPanel(s):s.mode==="beat"?beatPanel(s):s.mode==="return"?returnPanel(s):`<h3>${s.edit==="none"?"Ordinary run":"Edited copy"} · tick ${s.turn}</h3>
      <p id="count-sample"></p>
      <div class="row">${edit("x","X exit")}
        ${s.mode==="joint"?edit("y","Y flag"):""}
        ${s.edit!=="none"?'<button type="button" class="count-reset" data-count-edit="none">Reset</button>':""}</div>`}
    </div>`;
}

function details(s){
  if(s.mode==="nine")return nineDetails(s);
  if(s.mode==="fixed")return fixedDetails(s);
  if(s.mode==="fold")return foldDetails(s);
  if(s.mode==="beat")return beatDetails(s);
  if(s.mode==="return")return returnDetails(s);
  const joint=s.mode==="joint",file="TwoSixValve"+(joint?"Joint":"Fixed");
  const tag=(name,j,f)=>proof(file+"Simulation",(joint?"Joint.":"Fixed.")+name,counterRevision,joint?j:f);
  return `<section class="card">
      <h2>Why do two zeroes trigger a halt?</h2>
      <p>Start with X = 3 and Y = 0. The first instruction decreases X to 2. The second tests Y and takes its zero exit to label 4, HALT. Try Y = 2 to watch the program start restoring both counters instead.</p>
      <div class="jumps">${seek(0,"Start at label 0")}
        ${seek(s.turn,"Read the controls")}
        ${seek(s.turn+1,"Check the alarm")}</div>
      <p>At tick ${s.turn}, site 8 says whether X started at zero. Site ${s.pins[1]} says whether Y was positive. With a 1 at site ${joint?7:6}, Rule 30 computes NOR. Only two low controls complete <code>${s.pattern}</code> one tick later.</p>
      ${tag("exact",36,27)}${tag("correct",90,81)}
    </section>
    <section class="card">
      <h2>Change a signal after it forms</h2>
      <p>${joint?"Flip either control or both":"Flip the X exit"} after tick ${s.turn} is sampled. The purple cells show the original values. Inspect the next row to see which inputs changed. The edited copy follows the same rule from then on.</p>
      <p>Each row in the instruction table reads the label and both counters from physical cells. After an edit the table ends at the last certified instruction. The green window stays at the same sites throughout.</p>
      <details><summary>What is proved beyond the screen?</summary>
        <p>After tick ${s.end}, pinning one cell rules out every later match, including on edited copies. This proof holds for arbitrary natural inputs. The browser accepts 0–65,535 in each register. Its initial patch has ${s.seed.data.length} cells, with an alternating left tail and zeros on the right.</p>
        ${tag(joint?"independent":"changed_exit",22,22)}
        ${proof(file+"Sharp",(joint?"Joint":"Fixed")+".minimum",counterRevision,joint?52:51)}
      </details>
      <a class="source" href="#proof?route=counters">Two-counter proofs →</a>
    </section>`;
}

export function counterView({main,params,share,navTo,shareButton,intro,computer}){
  const standalone=computer==="trits";
  const mode=standalone?"nine":Object.hasOwn(counterModes,params.get("mode"))?params.get("mode"):"joint";
  const long=mode=>["return","beat","fold","fixed"].includes(mode);
  const speed=mode=>mode==="nine"?640:mode==="fold"||mode==="fixed"?2400:long(mode)?128:4;
  const max=mode=>mode==="nine"?2:mode==="fixed"?3:mode==="fold"?foldMax:mode==="beat"?beatMax:mode==="return"?returnMax:65535;
  const fit=(mode,v,f)=>v<=max(mode)?v:Math.min(max(mode),f);
  const x=fit(mode,integer(params.get("x"),mode==="fold"?3:mode==="beat"?0:long(mode)?4:3),4);
  const y=fit(mode,integer(params.get("y"),mode==="fold"?9:mode==="beat"?2:long(mode)?1:0),1);
  const options=mode==="nine"?[]:mode==="fixed"?fixedEdits:mode==="fold"?foldEdits(x,y):mode==="beat"?beatEdits:long(mode)?returnEdits(x,y):mode==="joint"?["x","y","xy"]:["x"];
  let s=twoCounter(mode,x,y,
    options.includes(params.get("edit"))?params.get("edit"):"none",
    nineValid(params.get("program"))?params.get("program"):undefined);
  const field=(label,value)=>`<label>${label} <input type="number" id="count-${label.toLowerCase()}" inputmode="numeric"
    min="0" max="${max(mode)}" step="1" required value="${value}"></label>`;
  main.innerHTML=intro("Two counters","Read two registers from Rule 30, program a transfer or watch for a stationary halt signal.",shareButton)+`
    <section class="bench count-bench">
      <div class="bar">
        ${standalone?'<h2>Registers</h2>':`<label class="preset"><select id="count-mode" aria-label="Counter layout">
          ${Object.entries(counterModes).map(([k,title])=>`<option value="${k}" ${k===mode?"selected":""}>${title}</option>`).join("")}
        </select>${icon("down",14)}</label>`}
        <form id="count-input" class="row">${field("X",s.x)}${field("Y",s.y)}<button class="outline">Load</button></form>
      </div>
      <div class="workspace">${stage(mode==="nine"?"Input":"Controls",mode==="nine"?"Readout":"Detector",false)}<aside class="monitor">${monitor(s)}</aside></div>
      ${controls("instruction")}
    </section>
    <div class="columns count-lessons">${details(s)}</div>`;
  const player=new Player(s,report,speed(mode));
  const link=()=>standalone?navTo("simulator",{computer,x:s.x,y:s.y,program:s.program,t:player.tick}):
    navTo("circuits",{demo:"counters",mode:s.mode,x:s.x,y:s.y,...(s.mode==="nine"?{program:s.program}:{edit:s.edit}),t:player.tick});
  const load=(next,t)=>{
    player.pause();
    s=next;
    for(const key of ["x","y"]){
      const field=$("#count-"+key);
      field.max=max(s.mode);
      field.value=s[key];
    }
    $(".count-bench .legend .pulse").textContent=s.mode==="nine"?"Input":"Controls";
    $(".count-bench .legend .data").textContent=s.mode==="nine"?"Readout":"Detector";
    player.tps=speed(s.mode);
    $(".count-bench .monitor").innerHTML=monitor(s);
    $(".count-lessons").innerHTML=details(s);
    player.load(s,t);
    history.replaceState(null,"",link());
  };
  if(!standalone)$("#count-mode").onchange=e=>{
    const mode=e.target.value;
    const next=twoCounter(mode,fit(mode,s.x,4),fit(mode,s.y,1));
    load(next,next.turn);
  };
  $("#count-input").onsubmit=e=>{
    e.preventDefault();
    load(twoCounter(s.mode,+$("#count-x").value,+$("#count-y").value,"none",s.program),0);
  };
  $(".count-bench .monitor").onchange=e=>{
    if(!e.target.matches("[data-nine-line]"))return;
    const i=+e.target.dataset.nineLine,ops=s.program.split(",");
    ops[i]=e.target.value;
    load(twoCounter("nine",s.x,s.y,"none",ops.join(",")),s.records[i+1].t);
    $("[data-nine-line='"+i+"']").focus({preventScroll:true});
  };
  const click=e=>{
    const change=e.target.closest("[data-nine]");
    if(change){
      const action=change.dataset.nine,example=action==="example";
      const ops=s.program.split(",");
      if(action==="add")ops.push("inc");
      if(action==="remove")ops.pop();
      const program=example||action==="reset"?nineDefault:ops.join(",");
      const next=twoCounter("nine",example?2:s.x,example?0:s.y,"none",program);
      load(next,example||action==="reset"?39:next.end);
      return;
    }
    if(e.target.closest("[data-count-example]")){load(twoCounter("return",4,1),768);return;}
    const jump=e.target.closest("[data-count-t]");
    if(jump){player.pause();player.seek(+jump.dataset.countT);return;}
    const button=e.target.closest("[data-count-edit]");
    if(!button)return;
    const k=button.dataset.countEdit;
    if(long(s.mode)){
      const focus=k==="none"?s.edit:k;
      const t=s.edits?s.edits[focus][0]:focus==="transfer"?s.transfer:s.drain;
      load(twoCounter(s.mode,s.x,s.y,s.edit===k?"none":k),t);
      $("[data-count-edit="+focus+"]").focus({preventScroll:true});
      return;
    }
    const keys=[..."xy"].filter(v=>s.edit.includes(v)!==(k===v)).join("");
    load(twoCounter(s.mode,s.x,s.y,k==="none"?"none":keys||"none"),s.turn+1);
    $("[data-count-edit="+(k==="none"?"x":k)+"]").focus({preventScroll:true});
  };
  $(".count-bench").onclick=click;
  $(".count-lessons").onclick=click;
  $("#share").onclick=()=>share(link());
  player.seek(params.has("t")?integer(params.get("t"),0):s.turn);
  return player;
}
