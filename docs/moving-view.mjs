import {$, $$, icon, Player, stage, controls, reduceMotion} from "./player.mjs";
import {act, moving, isTriple, MODES, PROGRAM, MAX_ROUNDS} from "./moving-engine.mjs";
import * as research from "./research.mjs";

const modes=["Down counter","Controlled flip","Mixed program","Three-bit gate","Toffoli"];
const nameOf=c=>Number(c)?"Controlled flip":"Decrement";
const print=n=>String(n).replace("-","−");
const theorem=(name,line)=>research.proof("MovingCounter","MovingCounter."+name,research.movingRevision??"main",line);
const option=(value,text,selected)=>`<option value="${value}" ${selected?"selected":""}>${text}</option>`;
const select=(id,label,options)=>`<label class="preset"><span>${label}</span><select id="${id}" aria-label="${label}">${options}</select>${icon("down",14)}</label>`;

function setup(s,code) {
  const tails=new Set(["0","1","01","1011","1100101",s.right]);
  const groups=[2,3].map(n=>`<optgroup label="${n} bits">${MODES.map((id,i)=>
    isTriple(id)===(n===3)?option(id,modes[i],s.mode===id):"").join("")}</optgroup>`).join("");
  return `<div class="bar">
    ${select("moving-mode","Mode",groups)}
    ${["XY","ABD"].map(names=>`<div class="row moving-inputs" data-count="${names.length}">
      ${[...names].map((name,i)=>`<button class="bit" id="moving-${name.toLowerCase()}"
      aria-label="Toggle input ${name}" data-index="${i}">${name}<b></b></button>`).join("")}</div>`).join("")}
    ${select("moving-right","Right tail",[...tails].map(tail=>option(tail,tail+"…",s.right===tail)).join(""))}
    <button class="outline" id="moving-extend">${icon("plus",15)}Extend run</button>
    <form id="moving-editor" hidden>
      <label for="moving-code">Commands</label>
      <input id="moving-code" value="${code}" autocomplete="off" spellcheck="false" inputmode="numeric" maxlength="${2*MAX_ROUNDS}" aria-describedby="moving-help">
      <button class="outline">Load</button>
      <span id="moving-help">0 decrements · 1 applies the controlled flip</span>
      <span id="moving-error" role="alert"></span>
    </form>
    </div>`;
}

function monitor() {
  return `<aside class="monitor" id="moving-pair">
    <div class="moving-live">
      <div class="row spread"><h3>Last read</h3><span class="minor" id="moving-sample"></span></div>
      <div id="moving-word">${["X","1","1","0","Y"].map((name,i)=>
        `<span class="${i===0||i===4?"data":""}"><b></b><small></small></span>`).join("")}</div>
      <div class="row spread"><span class="mono">XY = <b id="moving-xy"></b></span><span class="mono">X + 2Y = <b id="moving-value"></b></span></div>
    </div>
    <div class="moving-step">
      <div class="row spread"><h3 id="moving-index"></h3><span class="minor" id="moving-command"></span></div>
      <strong id="moving-op"></strong>
      ${["Input XY","X XOR Y","Output XY"].map((action,i)=>
        `<button class="moving-jump" data-moving-point="${i}"><span></span><span>${action}</span><b></b></button>`).join("")}
    </div>
    <div class="moving-action">
      ${select("moving-edit","Compare",["Ordinary run","Flip X","Flip Y","Flip XOR"].map((title,i)=>option(["","X","Y","Z"][i],title,i===0)).join(""))}
      <span id="moving-context" class="minor"></span>
    </div>
  </aside>
  <aside class="monitor" id="moving-triple" hidden>
    <div class="moving-live">
      <div class="row spread"><h3 id="moving-source"></h3><span class="minor" id="moving-time"></span></div>
      <div class="row spread triple-read"><span class="mono">ABD</span><b id="moving-abd"></b></div>
      <div id="moving-raw"></div>
      <div class="row spread"><span class="minor" id="moving-position"></span><span class="minor" id="moving-count"></span></div>
    </div>
    <div class="moving-step">
      <div class="row spread"><h3 id="moving-round"></h3><span class="minor" id="moving-gate"></span></div>
      ${["Input ABD","A XOR B","A AND B","Next ABD"].map((label,i)=>
        `<button class="moving-jump" data-triple-point="${i}"><span></span><span>${label}</span><b></b></button>`).join("")}
    </div>
    <div class="moving-action">
      <div class="row">
        <button class="outline" data-moving-tick="0">Seed · t 0</button>
        <button class="outline" data-moving-tick="8">Loaded · t 8</button>
      </div>
      <span id="moving-taps" class="minor"></span>
    </div>
  </aside>`;
}

function instructionList(s) {
  return s.events.slice(0,-1).map(e=>`<button data-moving-command="${e.k}" aria-label="Step ${e.k+1}, ${nameOf(e.command[0])}, tick ${e.tick}">${e.command[0]}</button>`).join("");
}

// The two input pairs with Y = 0 distinguish all eight final effects.
const effect=code=>["00","10"].map(xy=>[...code].reduce(act,xy)).join("");
function examples() {
  const rows=[["Never","11","10"],["If X = 0","1","0"],["If X = 1","001","000"],["Always","00","01"]];
  return rows.map(([when,...programs])=>`<tr><th scope="row">${when}</th>${programs.map(code=>
    `<td><button data-moving-code="${code}" aria-label="Load program ${code}">${code} ${icon("arrow",14)}</button></td>`
  ).join("")}</tr>`).join("");
}

function explanation() {
  return `<div class="columns moving-lessons" id="moving-pair-lessons">
    <section class="card">
      <h2>Two actions, four states</h2>
      <p>Read the green cells as <code>X110Y</code>. X is the low bit, so a pair of <code>01</code> means 2. The purple command is <code>C01110</code>. Its first bit selects the action.</p>
      <table><thead><tr><th>XY</th><th>Value</th><th>0 · Count down</th><th>1 · Flip if X = 0</th></tr></thead>
        <tbody>${[["00","11","01"],["10","00","10"],["01","10","00"],["11","01","11"]].map(([xy,zero,one],value)=>
          `<tr data-moving-input="${xy}"><td>${xy}</td><td>${value}</td><td>${zero}</td><td>${one}</td></tr>`).join("")}</tbody>
      </table>
      <p>Both actions toggle Y when the old X is zero. This is an active-low CNOT. The decrement also inverts X, subtracting one from <code>X + 2Y</code> and wrapping from 0 to 3.</p>
      <details><summary>How does the register move?</summary>
        <p>After k steps, at tick <code>4k</code>, read X at <code>−2k</code> and Y at <code>4 − 2k</code>. The next four ticks shift the word two sites left. The new pair is <code>(X ⊕ ¬C, Y ⊕ ¬X)</code>. Cells outside the eleven-site packet cannot change this update.</p>
        ${theorem("Register.act",70)}${theorem("counter",185)}${theorem("controlled",197)}
      </details>
    </section>
    <section class="card moving-sources">
      <h2>Where do the commands come from?</h2>
      <p>Choose a repeating mode to run indefinitely. Change the cells to the right and compare the samples. The register keeps working for any right continuation.</p>
      <div class="jumps">
        <button class="jump" data-moving-mode="counter">Down counter<b>…0100 1110</b>${icon("right",15)}</button>
        <button class="jump" data-moving-mode="cnot">Controlled flip<b>…1110 1110</b>${icon("right",15)}</button>
        <button class="jump" data-moving-mode="program">Mixed program<b>0 and 1</b>${icon("right",15)}</button>
      </div>
      <p>A finite program can mix the two commands in any order. Try up to ${MAX_ROUNDS} in this simulator. Each uses six initial cells. The next command appears without a reset or a new input.</p>
      <details><summary>Why can the modes repeat?</summary>
        <p>The repeating left background is <code>0100</code> for counting down and <code>1110</code> for a controlled flip. Four cells <code>1110</code> immediately precede the register. Every four ticks, this whole left pattern reappears at its new position. The display shows up to ${MAX_ROUNDS} steps.</p>
        ${theorem("Prefix.next",127)}${theorem("orbit",159)}
      </details>
      <details><summary>How a finite program is compiled</summary>
        <p>The compiler works backward from the last command. Given the eight sites to its right, changing the leftmost site in a nine-cell cone always flips the output four ticks later. This determines each missing initial bit. The command encoding is independent of X and Y.</p>
        <p>With zeros on both sides this takes exactly <code>6n + 5</code> initial sites for n commands. This is a separate two-action design from the <a href="#simulator">16-instruction computer</a>.</p>
        ${theorem("split",340)}${theorem("program_result",368)}
      </details>
    </section>
    <section class="card moving-effects">
      <h2>Eight possible final effects</h2>
      <p>Every program either keeps or flips X. It can flip Y in four ways, each based on the original X. Select a short program to try it.</p>
      <table><thead><tr><th>Flip Y</th><th>Keep X</th><th>Flip X</th></tr></thead><tbody>${examples()}</tbody></table>
      <p id="moving-equivalent"></p>
      <details><summary>What limits this register?</summary>
        <p>All eight effects are reversible. Even a long sequence cannot erase a bit or merge two inputs. This design has four register states and a fixed command stream. Universal computation would need a way to use unbounded memory.</p>
        ${theorem("normal",443)}${theorem("realize",466)}${theorem("distinct",470)}${theorem("injective",477)}
      </details>
    </section>
  <section class="card moving-trace"><h2>Track the intermediate bit</h2>
    <p>Two ticks into a step, the middle of the old register holds <code>X XOR Y</code>. Two ticks later, the same site holds its inverse, the new Y. Choose <b>Flip XOR</b> to change this physical cell on a diagnostic copy. Compare the following output to the ordinary run.</p>
    <details><summary>Which cells can change the next result?</summary>
      <p>Flip only X after a checkpoint and both next bits change. Flip only Y and the next X stays the same. The fixed cells between them are restored. In the diagnostic copy the sample shown at the flip tick comes before the intervention.</p>
      ${theorem("response",228)}${theorem("scratch",396)}${theorem("change_register",417)}${theorem("scratch_orbit",489)}
    </details>
    <details><summary>Inspect every sample</summary>
      <div class="table-wrap"><table>
        <thead><tr><th>Tick</th><th>X site</th><th>Data</th><th>Value</th><th>Command</th><th>XOR</th></tr></thead>
        <tbody id="moving-log"></tbody>
      </table></div>
    </details>
  </section>
  </div>`;
}

function log(s) {
  return s.events.map(e=>`<tr><td><button data-moving-tick="${e.tick}">${e.tick} ↗</button></td>
    <td>${print(e.site)}</td><td>${e.word}</td><td>${e.value}</td><td>${e.command??"—"}</td><td>${e.xor??"—"}</td></tr>`).join("");
}


function tripleLesson(mode) {
  const tof=mode==="toffoli";
  const rows=Array.from({length:8},(_,n)=>{
    const bits=n.toString(2).padStart(3,"0");
    const {events:[start,next],midpoints:[mid]}=moving({mode,bits,rounds:1});
    return `<tr data-triple-input="${bits}">
      <td><button data-triple-seed="${bits}" aria-label="Load input ${bits}">${bits} ↗</button></td>
      <td>${start.word}</td><td>${tof?mid.and:`${mid.xor} · ${mid.and}`}</td><td>${next.abd}</td></tr>`;
  }).join("");
  return `<section class="card">
    <h2>${tof?"Two controls and a target":"A half adder inside a register"}</h2>
    <p>${tof?
      "A and B stay fixed. When both are 1, every step flips D. Two steps always restore the original triple.":
      "A stays fixed. With A = 0, B + 2D counts up modulo four. With A = 1, B stays fixed and D flips only when B is zero."}</p>
    <p>Select an input to load it. The table shows the physical word on tick 8, the ${tof?"AND bit":"sum and carry"} on tick 10 and the next triple on tick 12.</p>
    <table><thead><tr><th>ABD</th><th>Word</th><th>${tof?"AND":"XOR · AND"}</th><th>Next</th></tr></thead>
      <tbody>${rows}</tbody></table>
    <details><summary>Where do the results appear?</summary>
      <p>At tick <code>8 + 4k</code>, the word begins at site <code>j = −4 − 2k</code>.
      ${tof?`Two ticks later, site <code>j + 1</code> holds A AND B. At the next checkpoint the new target is <code>D ⊕ (A ∧ B)</code>. Start D at 0 and the fifth cell of the word alternates between zero and A AND B.`:
        `Two ticks later, site <code>j + 2</code> holds A XOR B, the sum bit. Site <code>j + 5</code> holds A AND B, the carry bit. The next triple is <code>(A, B ⊕ ¬A, D ⊕ A ⊕ B)</code>.`}</p>
      ${tof?theorem("Toffoli.Ready.scratch",853)+theorem("Toffoli.conjunction",823)+theorem("Toffoli.involution",697):
        theorem("Three.Ready.halfAdder",839)+theorem("Three.count",640)+theorem("Three.modes",528)}
    </details>
  </section>

  <section class="card moving-trace">
    <h2>Three independent inputs</h2>
    <p>Each input button changes one initial cell. The repeating left background is <code>${tof?"0100":"1110"}</code>.
      ${tof?`The next eleven cells are <code>A1B0D010000</code>.`:
        `The next thirteen cells are <code>A1B100¬D100000</code>. Site 6 holds the inverse of D.`}
      Any cells can follow to the right.</p>
    <p>The first eight ticks load the register. Each four-tick step moves its word two cells left. Green marks the sites used to recover the bits. Purple marks the rest of the word.</p>
    <div class="jumps">
      <button class="jump" data-moving-mode="three">Three-bit gate<b>9 cells</b>${icon("right",15)}</button>
      <button class="jump" data-moving-mode="toffoli">Toffoli<b>7 cells</b>${icon("right",15)}</button>
    </div>
    <p>Each initial pattern repeats one gate indefinitely. A construction for mixing these gates or connecting multiple triples remains open.</p>
    <details><summary>How does the reader recover ABD?</summary>
      <p>${tof?`Number the seven cells from 0 to 6. A is cell 0. B is 1 when cells 5 and 6 match. D is 1 when cell 4 is 1 or when cell 0 is 1 and cell 5 is 0. The same decoder works for every word.`:
        `Read A, B and D directly from cells 0, 4 and 8. The other six cells form a pattern that lets the next step repeat the operation. The eight input triples stay distinguishable forever.`}</p>
      ${tof?theorem("Toffoli.Starts.adjust",710)+theorem("Toffoli.Ready.decode",741)+theorem("Toffoli.readout",817):
        theorem("Three.Starts.adjust",663)+theorem("Three.readout",626)+theorem("Three.persistent",674)}
    </details>
    <details><summary>Inspect every sample</summary>
      <div class="table-wrap"><table><thead><tr><th>Tick</th><th>Site</th><th>Word</th><th>ABD</th></tr></thead>
      <tbody id="moving-triple-log"></tbody></table></div>
    </details>
  </section>`;
}

function prepareTriple(s) {
  const lessons=$("#moving-triple-lessons");
  if(lessons.dataset.mode!==s.mode){
    lessons.innerHTML=tripleLesson(s.mode);
    lessons.dataset.mode=s.mode;
  }
  $("#moving-triple-log").innerHTML=s.events.map(e=>`<tr>
    <td><button data-moving-tick="${e.tick}">${e.tick} ↗</button></td>
    <td>${print(e.site)}</td><td>${e.word}</td><td>${e.abd}</td></tr>`).join("");
  $("#moving-caption").textContent=s.mode==="toffoli"?
    "At tick 8, read the seven-cell word. Two ticks later, a single cell holds A AND B.":
    "At tick 8, read the nine-cell word. Two ticks later, the green cells give the sum and carry of A and B.";
}

function displayTriple(s,t) {
  const tof=s.mode==="toffoli", loading=t<8;
  const e=s.events[Math.max(0,Math.floor((t-8)/4))];
  const word=loading?s.seed.data:e.word, start=loading?0:e.site;
  const taps=loading?s.pins:s.taps;
  $("#moving-source").textContent=loading?"Input":"Last read";
  $("#moving-time").textContent=loading?"t 0 · loading":`t ${e.tick} · ${e.k} / ${s.rounds}`;
  $("#moving-abd").textContent=loading?s.bits:e.abd;
  $("#moving-raw").innerHTML=[...word].map((bit,i)=>
    `<span class="${taps.includes(i)?"tap":""}" title="Site ${print(start+i)}">${bit}</span>`).join("");
  $("#moving-position").textContent=`Sites ${print(start)} … ${print(start+word.length-1)}`;
  $("#moving-count").textContent=loading?"":tof?"w[4] = "+word[4]:"B + 2D = "+e.value;
  const k=Math.min(e.k,s.rounds-1);
  const input=s.events[k], mid=s.midpoints[k], output=s.events[k+1];
  $("#moving-round").textContent="Step "+(k+1);
  $("#moving-gate").textContent=tof?(mid.and?"Flip D":"Keep D"):input.abd[0]==="0"?"Count up":"Controlled flip";
  const values=[input.abd,mid.xor,mid.and,output.abd];
  const ticks=[input.tick,mid.tick,mid.tick,output.tick];
  for(const button of $$("[data-triple-point]")){
    const i=Number(button.dataset.triplePoint);
    button.hidden=values[i]===null;
    button.dataset.movingTick=ticks[i];
    button.classList.toggle("now",ticks[i]===t);
    button.classList.toggle("coming",ticks[i]>t);
    $("span",button).textContent="t "+ticks[i];
    $("b",button).textContent=values[i];
  }
  $("#moving-taps").textContent=tof?`AND at site ${print(mid.andSite)}`:`XOR at ${print(mid.xorSite)} · AND at ${print(mid.andSite)}`;
  for(const tr of $$("[data-triple-input]"))tr.classList.toggle("active",tr.dataset.tripleInput===input.abd);
}

function updateMode(s) {
  const mixed=s.mode==="program", triple=isTriple(s.mode);
  for(const group of $$(".moving-inputs")){
    group.hidden=Number(group.dataset.count)!==s.bits.length;
    if(group.hidden)continue;
    for(const button of $$("button",group)){
      const v=s.bits[button.dataset.index];
      $("b",button).textContent=v;
      button.setAttribute("aria-pressed",String(v==="1"));
    }
  }
  $("#moving-pair").hidden=$("#moving-pair-lessons").hidden=triple;
  $("#moving-triple").hidden=$("#moving-triple-lessons").hidden=!triple;
  $("#moving-alternate").textContent=triple?"Back to two bits →":"Try three bits →";
  $(".moving .legend .pulse").textContent=triple?"Word":"Command";
  $("#moving-mode").value=s.mode;
  $("#moving-editor").hidden=!mixed;
  $("#moving-extend").hidden=mixed;
  $("#moving-extend").disabled=s.rounds===MAX_ROUNDS;
  $("#moving-edit").value=s.edit?.[0]??"";
  $("#moving-list").hidden=!mixed;
  $("#moving-list").innerHTML=mixed?instructionList(s):"";
  if(triple)prepareTriple(s);
  for(const b of $$("[data-moving-mode]"))b.classList.toggle("active",b.dataset.movingMode===s.mode);
  if(triple)return;
  $("#moving-log").innerHTML=log(s);
  const result=effect(s.commands);
  for(const b of $$("[data-moving-code]")){
    const match=effect(b.dataset.movingCode)===result;
    b.classList.toggle("active",match);
    if(match)$("#moving-equivalent").textContent=`The ${s.rounds}-step ${s.edit?"ordinary ":""}run has the same final effect as ${b.dataset.movingCode} on all four inputs.`;
  }
  const bits=s.seed.data.length;
  $("#moving-caption").textContent=s.edit?
    `Diagnostic copy. One cell changes after its sample at tick ${s.flips.keys().next().value}. Select the ordinary run to compare the same tick.`:
    mixed?`${s.rounds} ${s.rounds===1?"command":"commands"} in a ${bits}-cell patch. Purple marks the next command. Click a command above to jump to its input.`:
      "The repeating left tail supplies the same command at every checkpoint. Select a row in the step panel to inspect its cells.";
}

function stepAt(s,t) {
  if (s.edit!==null && t===4*(Number(s.edit.slice(1))+1)) return Number(s.edit.slice(1));
  return Math.min(s.rounds-1,Math.floor(t/4));
}

function display(s,t) {
  if(isTriple(s.mode))return displayTriple(s,t);
  const e=s.events[Math.floor(t/4)];
  const k=stepAt(s,t);
  const input=s.events[k], output=s.events[k+1];
  $("#moving-sample").textContent=`t ${e.tick} · step ${e.k} / ${s.rounds}`;
  $("#moving-xy").textContent=e.xy;
  $("#moving-value").textContent=e.value;
  $$("#moving-word span").forEach((cell,i)=>{
    $("b",cell).textContent=e.word[i];
    $("small",cell).textContent=print(e.site+i);
    cell.title=`Site ${e.site+i} · ${i===0?"X":i===4?"Y":"Spacer"}`;
  });
  $("#moving-index").textContent="Step "+(k+1);
  $("#moving-command").textContent=input.command;
  $("#moving-op").textContent=nameOf(input.command[0]);
  const values=[input.xy,input.xor,output.xy];
  const flip=input.flip==="Z"?1:input.flip?0:-1;
  for(const button of $$("[data-moving-point]")){
    const i=Number(button.dataset.movingPoint), tick=input.tick+2*i;
    button.dataset.movingTick=tick;
    button.classList.toggle("now",tick===t);
    button.classList.toggle("coming",tick>t);
    button.classList.toggle("changed",i===flip);
    $("span",button).textContent="t "+tick;
    $("b",button).textContent=values[i];
  }
  const context=$("#moving-context");
  context.classList.toggle("changed",s.edit!==null);
  if(s.edit!==null){
    const changed=Number(s.edit.slice(1)), e=s.events[changed];
    const ordinary=act(e.xy,e.command[0]);
    context.textContent=`Flip after t ${s.flips.keys().next().value} · next XY ${ordinary} → ${s.events[changed+1].xy}`;
  }else{
    context.textContent=s.mode==="program"?`${s.rounds*6} program cells + 5 data cells`:`XOR and next Y at site ${print(input.site+2)}`;
  }
  for(const tr of $$("[data-moving-input]"))tr.classList.toggle("active",tr.dataset.movingInput===input.xy);
  for(const button of $$("[data-moving-command]")){
    const i=Number(button.dataset.movingCommand);
    button.classList.toggle("now",i===k&&t<s.end);
    button.classList.toggle("done-step",i<e.k);
  }
}

export function movingView({main,params,share,navTo,shareButton,intro}) {
  const mode=MODES.includes(params.get("mode"))?params.get("mode"):"counter";
  const input=params.get("bits")??"", tail=params.get("right")??"";
  const bits=(isTriple(mode)?/^[01]{3}$/:/^[01]{2}$/).test(input)?input:undefined;
  const right=/^[01]{1,32}$/.test(tail)?tail:"0";
  const requested=Number(params.get("rounds"));
  let repeat=Number.isInteger(requested)&&requested>0?Math.min(MAX_ROUNDS,requested):8;
  const incoming=params.get("code")??"";
  let code=/^[01]+$/.test(incoming)&&incoming.length<=MAX_ROUNDS?incoming:PROGRAM;
  const branch=params.get("edit")??"";
  const limit=mode==="program"?code.length:repeat;
  const edit=!isTriple(mode)&&/^[XYZ]\d{1,3}$/.test(branch)&&Number(branch.slice(1))<limit?branch:null;
  let s=moving({mode,bits,right,code,rounds:repeat,edit});
  let pair="00", pairMode="counter";
  const triples={three:"000",toffoli:"110"};

  main.innerHTML=intro("Moving register","Follow two or three bits as they move left two sites every four ticks.",shareButton)+
    `<section class="bench moving" aria-label="Moving register simulation">${setup(s,code)}
    <div class="workspace">${stage("Command","Data")}${monitor()}</div>${controls("checkpoint")}
    <div id="moving-list" hidden></div></section>
    <p class="q-caption"><span id="moving-caption"></span> <button id="moving-alternate"></button></p>
    ${explanation()}<div class="columns moving-lessons" id="moving-triple-lessons" hidden></div>`;
  updateMode(s);
  const player=new Player(s,display,2);
  // Player fits very short runs to 19 columns. Keep the full command and
  // the five-bit register in view on a phone, including one-step examples.
  const initialZoom=sim=>sim.end<18 ? 0.88 : 2.15;
  player.scale(initialZoom(s));
  if(params.has("t"))player.seek(Number(params.get("t"))||0);
  else if(!reduceMotion.matches)player.play();

  function link() {
    const data={demo:"moving",mode:s.mode,bits:s.bits,right:s.right};
    if(s.mode==="program")data.code=code;
    else data.rounds=s.rounds;
    if(s.edit!==null)data.edit=s.edit;
    return navTo("feedback",{...data,t:player.tick});
  }
  function reload({mode=s.mode,bits=s.bits,right=s.right,edit=s.edit,tick=player.tick}) {
    const previousZoom=initialZoom(s);
    s=moving({mode,bits,right,code,rounds:repeat,edit});
    updateMode(s);
    player.load(s,tick);
    if(initialZoom(s)!==previousZoom)player.scale(initialZoom(s)/previousZoom);
    history.replaceState(null,"",link());
  }
  function switchMode(mode) {
    $("#moving-code").value=code;
    $("#moving-error").textContent="";
    if(isTriple(s.mode))triples[s.mode]=s.bits;
    else {pair=s.bits;pairMode=s.mode;}
    reload({mode,bits:isTriple(mode)?triples[mode]:pair,edit:null,tick:0});
  }
  $("#share").onclick=()=>share(link());
  $("#moving-mode").onchange=e=>switchMode(e.target.value);
  $("#moving-alternate").onclick=()=>{
    switchMode(isTriple(s.mode)?pairMode:"three");
    $(".moving").scrollIntoView({block:"start"});
  };
  for(const button of $$("#moving-pair-lessons [data-moving-mode]"))button.onclick=()=>{
    switchMode(button.dataset.movingMode);
    $(".moving").scrollIntoView({block:"start"});
  };
  for(const button of $$("[data-moving-code]"))button.onclick=()=>{
    code=button.dataset.movingCode;
    switchMode("program");
    $(".moving").scrollIntoView({block:"start"});
  };
  $$(".moving-inputs button").forEach(button=>button.onclick=()=>{
    const i=Number(button.dataset.index);
    const next=[...s.bits];
    next[i]=String(1-next[i]);
    reload({bits:next.join("")});
  });
  $("#moving-right").onchange=e=>reload({right:e.target.value});
  $("#moving-extend").onclick=()=>{
    repeat=Math.min(MAX_ROUNDS,repeat*2);
    reload({});
  };
  $("#moving-edit").onchange=e=>{
    const k=stepAt(s,player.tick);
    if(!e.target.value)reload({edit:null});
    else reload({edit:e.target.value+k,tick:4*(k+1)});
  };
  $("#moving-editor").onsubmit=e=>{
    e.preventDefault();
    const next=$("#moving-code").value.replace(/\s/g,"");
    if(!/^[01]+$/.test(next)||next.length>MAX_ROUNDS) {
      $("#moving-error").textContent=`Enter 1–${MAX_ROUNDS} binary commands.`;
      return;
    }
    $("#moving-error").textContent="";
    code=next;
    reload({edit:null,tick:0});
  };
  $("#moving-list").onclick=e=>{
    const button=e.target.closest("[data-moving-command]");
    if(button)player.seek(4*Number(button.dataset.movingCommand));
  };
  for(const button of $$("[data-moving-point]"))button.onclick=()=>player.seek(Number(button.dataset.movingTick));
  $("#moving-triple").onclick=e=>{
    const button=e.target.closest("[data-moving-tick]");
    if(button)player.seek(Number(button.dataset.movingTick));
  };
  $("#moving-triple-lessons").onclick=e=>{
    const button=e.target.closest("button");
    if(!button)return;
    const {movingMode,tripleSeed,movingTick}=button.dataset;
    if(movingMode)switchMode(movingMode);
    else if(tripleSeed)reload({bits:tripleSeed,tick:8});
    else player.seek(Number(movingTick));
    $(".moving").scrollIntoView({block:"start"});
  };
  $("#moving-log").onclick=e=>{
    const button=e.target.closest("[data-moving-tick]");
    if(!button)return;
    player.seek(Number(button.dataset.movingTick));
    $(".moving").scrollIntoView({block:"start"});
  };
  return player;
}
