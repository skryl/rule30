import {$, $$, icon, Player, stage, controls, reduceMotion} from "./player.mjs";
import {wake, bank, probe, archiveGates, popArchive, DEFAULT_BITS, MAX_BITS, TAPS, WIDTH, TICKS, DEPTH} from "./wake-engine.mjs";
import * as research from "./research.mjs";

const theorem=(name,line)=>research.proof("Wake","Wake."+name,research.wakeRevision??"main",line);
const site=n=>String(n).replace("-","−");
const hex=i=>i.toString(16).toUpperCase();
const gates=["Zero","NOR","¬a ∧ b","¬a","a ∧ ¬b","¬b","XOR","NAND",
             "AND","XNOR","Copy b","a → b","Copy a","b → a","OR","One"];
const modes={bank:"16 gates",nand:"NAND link",right:"Rightward link"};

function layout(bits) {
  return `<section class="bench wake" aria-label="Five-bit memory simulation">
    <div class="bar">
      <div class="wake-modes" role="group" aria-label="View">
        ${Object.entries(modes).map(([key,label])=>`<button data-wake-mode="${key}">${label}</button>`).join("")}
      </div>
      <form id="wake-form">
        <label for="wake-bits">Input</label>
        <input id="wake-bits" type="text" inputmode="numeric" maxlength="64" autocomplete="off" spellcheck="false"
          value="${bits}" aria-label="Input bits" aria-describedby="wake-error">
        <button class="outline">Load</button>
      </form>
      <span id="wake-error" role="alert"></span>
    </div>
    <div class="workspace">${stage("Source","Readout")}
      <aside class="monitor">
        <div class="wake-sample">
          <div class="row spread"><h3 id="wake-label">Checkpoint</h3><button class="minor" id="wake-check"></button></div>
          <div class="wake-words">
            <span>Reader</span><span>Last five inputs</span><span>Next</span>
            <b id="wake-visible"></b><div id="wake-history">${"00000".split("").map(()=>"<b></b>").join("")}</div><b id="wake-next"></b>
          </div>
        </div>
        <div id="wake-bank">
          <div class="row spread"><h3 id="wake-pair"></h3><button id="wake-read" class="minor"></button></div>
          <div id="wake-gates">${gates.map((name,i)=>`<button data-wake-gate="${hex(i)}">
            <small>${hex(i)}</small><b>·</b><span>${name}</span></button>`).join("")}</div>
          <button id="wake-tap" class="row spread"><span></span><b></b></button>
        </div>
        <div id="wake-link" hidden>
          <div class="row spread"><h3 id="wake-route"></h3><span class="minor" id="wake-delta"></span></div>
          ${["source","result"].map(id=>`<button id="wake-${id}" class="wake-probe">
            <span></span><b></b><small></small></button>`).join("")}
          <button id="wake-protected" class="minor"></button>
          <button id="wake-flip" class="outline"></button>
          <span class="minor" id="wake-verdict"></span>
        </div>
      </aside>
    </div>
    ${controls("sample")}
    <div class="wake-trace"><h3>After input</h3><div id="wake-steps"></div></div>
  </section>
  <p id="wake-caption" class="q-caption"></p>`;
}

function lessons() {
  return `<div class="columns wake-lessons">
    <section class="card">
      <h2>A constant reader, a changing history</h2>
      <p>The original <a href="#circuits?demo=packets&machine=bit">bit reader</a> starts at 1. Five <code>hold</code> packets prepare the memory. Your bits arrive as <code>hold</code> for 0 and <code>set</code> for 1. Both leave the reader at 1.</p>
      <div class="row spread wake-row"><h3>245 cells</h3><span class="minor" id="wake-window-label"></span></div>
      <div id="wake-window" role="img"></div>
      <p>The eleven purple cells encode the reader. The remaining 234 cells distinguish all 32 five-bit histories. Each new input drops the oldest bit and joins on the right.</p>
      <details><summary>Read the word in physical coordinates</summary>
        <p>After k inputs, read at tick <code>780 + 156k</code> from site <code>j = −440 − 88k</code>. Each input c updates the five-bit number s to <code>(2s + c) mod 32</code>. All packets are present at tick zero.</p>
        ${theorem("warm",292)}${theorem("unchanged",116)}${theorem("distinct",83)}${theorem("five",147)}
      </details>
      <details><summary>Why do sixteen gates light up together?</summary>
        <p>Call the two newest inputs a and b, with b the newer one. Ten ticks after each read, sixteen distinct sites give all functions of a and b. Select a gate to inspect its site in the diagram.</p>
        <p>Here gate f returns bit <code>2a + b</code> of the hexadecimal number f. This orders the inputs differently from the <a href="#simulator?op=7">serial computer</a>. The sixteen sites coexist on one row.</p>
        ${theorem("outputs",126)}${theorem("compute",138)}
      </details>
    </section>
    <section class="card">
      <h2>Follow one result to the next gate</h2>
      <p>A second gate combines the first result u with the next packet c. Choose a link and follow the two physical cells.</p>
      <div class="jumps">
        <button class="jump" data-wake-example="nand">NAND twice<b>151 ticks</b>${icon("right",15)}</button>
        <button class="jump" data-wake-example="right">Two sites right<b>168 ticks</b>${icon("right",15)}</button>
      </div>
      <p>Try <b>Flip source</b>. A diagnostic copy changes one cell just after sampling it. With c = 1 the later answer changes. With c = 0 it stays at 1. The original reader and unread packets survive both tests.</p>
      <p>This is feed-forward computation. We have yet to route a result back into the unread commands so it can decide what happens next.</p>
      <details><summary>Gate formulas and physical sites</summary>
        <p>Relative to checkpoint (t, j), read <code>u = NAND(a, b)</code> at (t + 10, j + 61). Read <code>NAND(u, c)</code> at (t + 161, j + 40).</p>
        <p>The rightward link reads <code>u = a ∨ ¬b</code> at (t + 11, j + 60). Gate D gives the same value one tick earlier at a different site. The destination (t + 179, j + 62) holds <code>u ∨ ¬c</code>.</p>
        ${theorem("every_clock",276)}${theorem("nand_read",214)}${theorem("right_read",246)}${theorem("protected_reader",404)}
      </details>
    </section>
  </div>
  <section class="card deep wake-archive">
    <h2>Recover the input from the final row</h2>
    <p>The last five bits fit in the rolling memory. A larger block from the final gate row preserves the entire input. This external decoder works backward from that block alone on the ordinary run.</p>
    <div class="wake-rewind">
      <div><h3>Recovered input</h3><code id="wake-recovered"></code></div>
      <div><h3>Gates 0 through F</h3><code id="wake-decoded"></code></div>
      <div><h3>Block remaining</h3><code id="wake-size"></code></div>
    </div>
    <div class="row wake-actions">
      <button class="outline" id="wake-prev">${icon("back",15)} Rewind one</button>
      <button class="outline" id="wake-all">Decode all</button>
      <button class="plain" id="wake-reset">${icon("restart",15)} Reset</button>
    </div>
    <details><summary>How can one block recover every earlier gate?</summary>
      <p>At tick t + 10 of the last checkpoint, take <code>1220 + 244k</code> cells starting at site j + 21. Gate A reports the latest bit. Drop 244 cells from the left and run 156 inverse scans from right to left. The reconstructed block gives the previous gates. Repeat until only the warm-up block remains.</p>
      <p>The browser performs these scans outside the simulation. No cell in the Rule 30 orbit runs this decoder or receives its output.</p>
      ${theorem("pop_archive",450)}${theorem("read_archive",469)}${theorem("archive_separates",486)}
    </details>
  </section>`;
}

function archiveDecoder(initial) {
  let block, recovered;
  function show() {
    const k=block.length/WIDTH-DEPTH;
    $("#wake-size").textContent=block.length+" cells";
    $("#wake-decoded").textContent=archiveGates(block).join("");
    $("#wake-recovered").textContent="·".repeat(Math.max(0,k-1))+recovered;
    $("#wake-prev").disabled=$("#wake-all").disabled=k===0;
    $("#wake-reset").disabled=block===initial;
  }
  function back() {
    block=popArchive(block);
    if(block.length>WIDTH*DEPTH)recovered=archiveGates(block)[10]+recovered;
  }
  $("#wake-prev").onclick=()=>{back();show();};
  $("#wake-all").onclick=()=>{
    while(block.length>WIDTH*DEPTH)back();
    show();
  };
  $("#wake-reset").onclick=()=>{
    block=initial;
    recovered=String(archiveGates(block)[10]);
    show();
  };
  $("#wake-reset").onclick();
}

function program(s) {
  $("#wake-steps").innerHTML=["Start",...s.bits].map((v,i)=>
    `<button data-wake-k="${i}" aria-label="${i?"After input "+i:"Warm-up complete"}, tick ${s.events[i].tick}">${v}</button>`).join("");
  archiveDecoder(s.archive);
}

function showWord(s,e) {
  const word=s.read(e.tick,e.site,245);
  $("#wake-window-label").textContent=`t ${e.tick} · ${site(e.site)} … ${site(e.site+244)}`;
  const grid=$("#wake-window");
  grid.innerHTML=[...word].map((v,i)=>`<i class="${v==="1"?"one":""}" title="Site ${site(e.site+i)} = ${v}"></i>`).join("");
  grid.setAttribute("aria-label",`Reader ${word.slice(0,11)} and 234 cells encoding history ${e.history}`);
}

function showBank(s,e,t) {
  const arrived=t>=e.tick+10;
  const pair=e.history.slice(-2);
  $("#wake-pair").textContent=t<e.tick?"First pair":`a = ${pair[0]} · b = ${pair[1]}`;
  $("#wake-read").textContent=`t ${e.tick+10} ↗`;
  for(const button of $$("[data-wake-gate]")){
    const code=button.dataset.wakeGate, i=parseInt(code,16);
    const value=arrived?e.gates[i]:"·";
    const j=site(e.site+10+TAPS[i]);
    $("b",button).textContent=value;
    button.classList.toggle("one",value===1);
    button.setAttribute("aria-pressed",String(i===s.gate));
    button.title=`Gate ${code} · ${gates[i]} · site ${j}`;
  }
  const j=site(e.site+10+TAPS[s.gate]);
  $("#wake-tap span").textContent=hex(s.gate)+" · "+gates[s.gate];
  $("#wake-tap b").textContent=`Site ${j} ↗`;
  $("#wake-caption").textContent=t<e.tick?
    "Five hold packets prepare the memory. Choose Start to jump to the first sixteen gate readings.":
    "Select a gate to inspect the physical cell that gives its answer. Each group of sixteen answers comes from one row, ten ticks after the checkpoint.";
}

function showLink(s,t) {
  const {sourceTick,sourceSite,resultTick,resultSite,source,input,result,original,flip,event}=s;
  const nand=s.mode==="nand", c=Number(event.next==="set");
  $("#wake-route").textContent=nand?"NAND twice":"Two sites right";
  $("#wake-delta").textContent=`+${resultTick-sourceTick} ticks`;
  for(const [id,tick,x,value,label] of [
    ["source",sourceTick,sourceSite,source,nand?"a NAND b":"a OR ¬b"],
    ["result",resultTick,resultSite,result,nand?`${input} NAND ${c}`:`${input} OR ¬${c}`],
  ]){
    const button=$("#wake-"+id);
    $("span",button).textContent=label;
    $("b",button).textContent=value;
    $("small",button).textContent=`t ${tick} · site ${site(x)} ↗`;
    button.classList.toggle("upcoming",tick>t);
    button.classList.toggle("here",tick===t);
  }
  $("#wake-protected").textContent=`Reader at t ${s.readerTick} · ${s.preserved} ↗`;
  $("#wake-flip").textContent=flip?"Restore ordinary run":"Flip source";
  $("#wake-flip").setAttribute("aria-pressed",String(flip));
  $("#wake-verdict").textContent=flip?
    `Source ${source} → ${input} · result ${original} → ${result}`:
    c?"Try flipping the source.":"With c = 0 the result stays 1.";
  $("#wake-caption").textContent=flip?
    `Diagnostic copy. One cell at site ${site(sourceSite)} changes from ${source} to ${input} after the tick ${sourceTick} sample. The destination ${original===result?"stays at 1":"changes"}.`:
    `The upper cell supplies u. The lower cell combines u with the next input c = ${c}. Select either reading to inspect its parents.`;
}

export function wakeView({main,params,share,navTo,shareButton,intro,packets}) {
  const raw=params.get("bits")??"";
  const bits=/^[01]+$/.test(raw)&&raw.length<=MAX_BITS?raw:DEFAULT_BITS;
  const initial=Object.hasOwn(modes,params.get("mode"))?params.get("mode"):"bank";
  const code=params.get("gate")??"";
  let gate=/^[0-9a-f]$/i.test(code)?parseInt(code,16):7;
  const index=Number(params.get("k"));
  let k=Number.isInteger(index)&&index>=0&&index<=bits.length?index:0;
  let base=wake(packets.bit,bits),lastView,lastEvent;
  main.innerHTML=intro("Five-bit memory","One reader stays at 1 while nearby cells remember five inputs and compute sixteen gates.",shareButton)+
    layout(bits)+lessons();
  program(base);

  function display(s,t) {
    const isBank=s.mode==="bank";
    k=isBank?s.index(t):s.k;
    const e=base.events[k], ready=t>=e.tick;
    // Values change at sample times. The canvas still draws every tick.
    const view=[s.mode,k,s.flip,gate,ready,t>=e.tick+10,t===s.sourceTick,t>s.sourceTick,t===s.resultTick].join("/");
    if(view===lastView)return;
    lastView=view;
    $("#wake-label").textContent=ready?`Checkpoint ${k}`:isBank?"Warm-up":"Selected read";
    $("#wake-check").textContent=`t ${e.tick} ↗`;
    $("#wake-visible").textContent=ready?e.visible:"·";
    $("#wake-next").textContent=ready?Number(e.next==="set"):"·";
    $$("#wake-history b").forEach((cell,i)=>cell.textContent=ready?e.history[i]:"·");
    for(const button of $$("[data-wake-k]")){
      const i=Number(button.dataset.wakeK);
      button.setAttribute("aria-current",i===k?"step":"false");
      button.classList.toggle("past",i<k);
    }
    if(lastEvent!==e){showWord(base,e);lastEvent=e;}
    if(isBank)showBank(s,e,t);else showLink(s,t);
  }

  function select(mode,flip=false) {
    lastView=null;
    $("#wake-bank").hidden=mode!=="bank";
    $("#wake-link").hidden=mode==="bank";
    for(const b of $$("[data-wake-mode]"))b.setAttribute("aria-pressed",String(mode===b.dataset.wakeMode));
    return mode==="bank"?bank(base,gate):probe(base,mode,k,flip);
  }
  const first=select(initial,params.get("flip")==="1");
  const firstTick=initial==="bank"?base.events[k].tick+10:first.sourceTick;
  const player=new Player(first,display,initial==="bank"?78:45);
  player.seek(params.has("t")?Number(params.get("t"))||0:firstTick);
  if(!reduceMotion.matches&&!params.has("t")&&!params.has("k")&&!params.has("mode"))player.play();

  function link() {
    const s=player.sim;
    const data={demo:"wake",bits:base.bits,mode:s.mode,k,gate:hex(gate)};
    if(s.flip)data.flip=1;
    return navTo("circuits",{...data,t:player.tick});
  }
  function reload(mode,flip=false,atResult=false) {
    const s=select(mode,flip);
    player.tps=mode==="bank"?78:45;
    const tick=mode==="bank"?base.events[k].tick+10:atResult?s.resultTick:s.sourceTick;
    player.load(s,tick);
    history.replaceState(null,"",link());
  }
  function inspect(t,j) {
    player.seek(t);
    player.inspect(t,j);
  }
  function inspectGate() {
    const e=base.events[k];
    inspect(e.tick+10,e.site+10+TAPS[gate]);
  }
  $("#share").onclick=()=>share(link());
  $("#wake-form").onsubmit=e=>{
    e.preventDefault();
    const bits=$("#wake-bits").value.replace(/\s/g,"");
    if(!/^[01]+$/.test(bits)||bits.length>MAX_BITS){
      $("#wake-error").textContent=`Enter 1–${MAX_BITS} bits.`;
      return;
    }
    $("#wake-error").textContent="";
    $("#wake-bits").value=bits;
    base=wake(packets.bit,bits);
    program(base);
    k=0;
    reload(player.sim.mode);
  };
  for(const button of $$("[data-wake-mode]"))button.onclick=()=>reload(button.dataset.wakeMode);
  $("#wake-steps").onclick=e=>{
    const button=e.target.closest("[data-wake-k]");
    if(!button)return;
    k=Number(button.dataset.wakeK);
    reload(player.sim.mode);
  };
  $("#wake-check").onclick=()=>player.seek(base.events[k].tick);
  $("#wake-read").onclick=()=>player.seek(base.events[k].tick+10);
  $("#wake-tap").onclick=inspectGate;
  for(const b of $$("[data-wake-gate]"))b.onclick=()=>{
    gate=parseInt(b.dataset.wakeGate,16);
    reload("bank");
    inspectGate();
  };
  for(const id of ["source","result","protected"])$("#wake-"+id).onclick=()=>{
    const s=player.sim, key=id==="protected"?"reader":id;
    inspect(s[key+"Tick"],s[key+"Site"]);
  };
  $("#wake-flip").onclick=()=>reload(player.sim.mode,!player.sim.flip,true);
  for(const b of $$("[data-wake-example]"))b.onclick=()=>{
    const active=base.events.findIndex(e=>e.next==="set"&&e.history.endsWith("11"));
    if(active>=0)k=active;
    else if(base.bits.includes("1"))k=base.bits.indexOf("1");
    reload(b.dataset.wakeExample);
    $(".wake").scrollIntoView({block:"start"});
  };
  return player;
}
