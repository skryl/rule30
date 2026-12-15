import {catalog} from "./catalog.mjs";
import {structureBrowser} from "./structures.mjs";
import {pingView} from "./ping-view.mjs";
import {program, PRINT, GATES, INPUTS, expected, experiment} from "./engine.mjs";
import {$, $$, icon, pad, Player, stage, controls, reduceMotion} from "./player.mjs";
import {experiments, proof, programRevision} from "./research.mjs";
import {roadmap,showProofs} from "./proof-view.mjs";

import {feedback} from "./feedback.mjs";
import {movingView} from "./moving-view.mjs";
import {clockView} from "./clock-view.mjs";
import {wakeView} from "./wake-view.mjs";
import {weightedView} from "./weighted-view.mjs";
import {packetView} from "./packet-view.mjs";
import {counterView} from "./two-counter-view.mjs";
import {loopView} from "./loop.mjs";

const modal=$("#modal"),main=$("#content");
const defaults=[
  ["Print “RULE 30”",PRINT,"11"],
  ["Count modulo 4","6666","00"],
  ["Five-gate chain","76E8A","11"],
  ["Invert and restore","3369CC","10"],
];
const fmtBits = value => Number.parseInt(value,2).toString(16).toUpperCase().padStart(2,"0");
const pairToggles=ab=>["A","B"].map((name,i)=>'<button type="button" class="bit" data-bit="'+i+'" aria-label="Toggle input '+name+'" aria-pressed="'+(ab[i]==="1")+'">'+name+' <b>'+ab[i]+'</b></button>').join("");
const readPair=root=>$$(".bit b",root).map(b=>b.textContent).join("");
function bindBits(root,change=()=>{}) {
  $$(".bit",root).forEach(btn=>btn.onclick=()=>{
    const digit=$("b",btn);
    digit.textContent=1-Number(digit.textContent);
    btn.setAttribute("aria-pressed",digit.textContent==="1");
    change(readPair(root));
  });
}
const navTo=(page,params={})=>"#"+page+(Object.keys(params).length?"?"+new URLSearchParams(params):"");
function go(hash) {
  if(location.hash===hash)route();else location.hash=hash;
}
function dialog(title,body) {
  modal.innerHTML='<div class="dialog-top"><h2 id="dialog-title">'+title+'</h2><button aria-label="Close" class="icon close">'+icon("close")+"</button></div>"+body;
  $(".close",modal).onclick=()=>modal.close();
  modal.onpointerdown=e=>{if(e.target===modal){
    const r=modal.getBoundingClientRect();
    if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)modal.close();
  }};
  modal.showModal();
}
let noticeTimer,player;
function notice(text) {
  const node=$("#notice");node.textContent=text;node.classList.add("show");
  clearTimeout(noticeTimer);noticeTimer=setTimeout(()=>node.classList.remove("show"),3200);
}
function share(hash) {
  const url=location.href.split("#")[0]+hash;
  navigator.clipboard?.writeText(url).then(()=>notice("Link copied with the current input and tick.")).catch(fallback)??fallback();
  function fallback(){
    dialog("Share this run",'<label>Copy the link<input id="copy-link" readonly></label>');
    $("#copy-link").value=url;$("#copy-link").select();
  }
}
const shareButton='<button class="outline" id="share">'+icon("link",17)+'Share</button>';
function intro(title,sub,actions="") {
  return '<div class="intro"><div><h1>'+title+'</h1><p>'+sub+'</p></div><div class="actions">'+actions+'</div></div>';
}
function runInfo(s) {
  player.pause();
  dialog("How the computer works",'<ol class="lessons">'+
    '<li><b>Start with one row.</b> Each square stores a zero or one. The compiler prepares '+s.seed.data.length.toLocaleString("en-US")+' cells for this run, including the eight data cells. A 28-cell pattern repeats to the left. Zeros extend to the right.</li>'+
    '<li><b>Apply one rule everywhere.</b> Time runs down. Each cell reads three neighbors in the row above. Its new value is <code>left XOR (center OR right)</code>. Select a cell to see that calculation. Dim rows show upcoming ticks.</li>'+
    '<li><b>Follow the green cells.</b> The eight-cell register moves one site left per tick. Each purple pair is a command pulse. In the aligned view the register stays in one column. The entire program is present at tick zero.</li>'+
    '<li><b>Read B after each instruction.</b> Each result contributes one bit. The display groups eight bits into a character, high bit first. Only two bits live in the register. The browser keeps the transcript.</li></ol>'+
    '<p class="muted">Space plays or pauses. Arrow keys step through ticks. Hold Shift to jump an instruction. Focus the grid and use the arrows to inspect cells.</p>'+
    '<a class="text-link" href="#instructions?op=7">Explore the NAND instruction '+icon("arrow")+'</a><a class="text-link" href="./rule30-computer.pdf">Read the whitepaper (PDF) →</a>');
}
function edit(s) {
  player.pause();
  dialog("Edit program",'<form id="editor"><label for="hex">Hex instructions</label>'+
    '<textarea id="hex" spellcheck="false" rows="5" autocomplete="off" maxlength="1024"></textarea>'+
    '<p class="muted">One digit per instruction, up to 128. Spaces and line breaks are ignored.</p>'+
    '<div class="row spread"><b>Initial registers</b><div class="row">'+pairToggles(s.input)+'</div></div>'+
    '<p class="error" role="alert"></p><div class="row spread"><a href="#instructions">Instruction reference →</a>'+
    '<button type="submit" class="solid">'+icon("play",16)+'Load program</button></div></form>');
  $("#hex").value=s.code.match(/.{1,8}/g).join(" ");
  bindBits(modal);
  $("#editor").onsubmit=e=>{
    e.preventDefault();
    const code=$("#hex").value.replace(/\s/g,"").toUpperCase();
    if(!/^[0-9A-F]{1,128}$/.test(code)) {
      $(".error",modal).textContent="Enter 1–128 instructions using 0–9 or A–F.";return;
    }
    const ab=readPair(modal);modal.close();go(navTo("simulator",{code,ab}));
  };
}
function layout(s) {
  const label=defaults.findIndex(([,code])=>s.code===code);
  return intro("Rule 30 computer","Run a two-bit program inside a cellular automaton. Every row is one tick.",
      '<button id="guide" class="plain">'+icon("info",17)+'How it works</button>'+shareButton)+
    '<section class="bench" aria-label="Program simulator"><div class="bar">'+
      '<div class="row choose">'+icon("program",21)+'<label class="preset"><select id="preset" aria-label="Program">'+
      defaults.map(([name],i)=>'<option value="'+i+'" '+(i===label?'selected':'')+'>'+name+'</option>').join("")+
      (label===-1?'<option value="-1" selected>Custom program</option>':"")+
      '</select>'+icon("down",16)+'</label></div>'+
      '<div class="metadata"><span>'+s.ops.length+' instructions</span><span>'+s.end+' ticks</span></div>'+
      '<button id="edit" class="outline">'+icon("edit",16)+'Edit program</button></div>'+
      '<div class="workspace">'+stage()+
      '<aside class="monitor"><div class="out-panel"><div class="row spread"><h3>Serial output</h3>'+
      '<button id="format" class="micro" title="Switch between ASCII and hexadecimal">ASCII '+icon("down",12)+'</button></div>'+
      '<div id="letters"></div><div class="binary" id="binary"></div>'+
      '<div class="row spread minor"><span id="out-count"></span><span id="byte"></span></div></div>'+
      '<div class="now-panel"><div class="row spread"><h3>Instruction</h3><span id="position" class="mono muted"></span></div>'+
      '<a id="gate" class="current-gate"></a><div id="pulses"></div></div>'+
      '<div class="registers"><div class="row spread"><h3>Registers</h3><span id="sample-time" class="minor"></span></div>'+
      '<div class="row" id="ab"></div></div></aside></div>'+
      controls()+'</section>'+
    '<div class="columns"><section class="card listing"><div class="row spread"><h2>Program listing</h2><span class="light">HEX</span></div>'+
      '<p>Jump to any instruction or sample a complete byte.</p>'+
      '<div id="listing"></div><details><summary>Read the output transcript</summary><div class="table-wrap"><table><thead><tr><th>#</th><th>Op</th><th>Tick</th><th>AB in</th><th>AB out</th><th>Bit</th></tr></thead><tbody id="log"></tbody></table></div></details></section>'+
    '<section class="card inner"><h2>Inside the register</h2><p>The last two decoded bits are A and B. Toggle an input to rerun from tick zero.</p>'+
      '<div class="row spread"><span>Initial bits</span><div class="row" id="start-bits">'+pairToggles(s.input)+'</div></div>'+
      '<div class="eight" id="physical"></div><p id="word-state"></p>'+
      '<details><summary>How eight cells store two bits</summary><p>The code <code>10A1AA0B</code> holds at instruction boundaries. In the moving frame A appears at 3, 5 and 6. B is at 8. At tick <i>t</i>, coordinate <i>j</i> is physical site <i>j − t</i>.</p>'+
      '<p>Pulses specify the pair at −1 and 0. The compiler works backward from a repeating background to encode them. The 28 cells per pulse sit entirely to the left of the register.</p>'+
      proof("Register","Register.computer")+proof("Commands","Commands.restore")+'</details>'+
      '<details><summary>Who stores the output?</summary><p>The program encodes a sequence of results. The page records B at each instruction boundary, taking the first bit of each byte as most significant. The register cannot consult that history.</p>'+
      '<p>In the print example, try changing A. The first character changes. Instruction 8 clears both bits, so later characters stay the same.</p>'+proof("Print","Serial.message",programRevision,56)+'</details></section></div>'+
      '<div class="next"><div><h2>Can this run any program?</h2><p>The two-bit register has four states. Other layouts can <a class="source" href="#circuits?demo=programs&mode=paired">reuse a previous write</a>, <a class="source" href="#circuits?demo=programs&mode=branch">repeat conditional tests</a> or <a class="source" href="#circuits?demo=growth&mode=append">grow a tape and read old records</a>. Programming those operations together remains open.</p></div><a class="outline" href="#proof">Explore universality '+icon("arrow")+'</a></div>';
}
function chunk(value) {
  const c=parseInt(value,2);
  return c<32||c>126?"·":String.fromCharCode(c);
}
function digits(group) {
  return Array.from({length:8},(_,i)=>'<span class="'+(group[i]==="1"?"one":group[i]==="0"?"zero":"empty")+'">'+(group[i]??"·")+'</span>').join("");
}
function drawPulses(node,op,t) {
  const n=t-op.start;
  node.innerHTML='<div class="signal">'+Array.from(op.pulses,(digit,i)=>'<span class="'+(i<n?"consumed":i===n?"active":"")+'">'+digit+'</span>').join("")+'</div><span class="minor">'+n+' / '+op.pulses.length+' ticks</span>';
}
function simulator(params) {
  let s;
  try {s=program(params.get("code")??PRINT,params.get("ab")??"11");}
  catch(e){notice(e.message);s=program(PRINT,"11");}
  main.innerHTML=layout(s);
  const ops=s.ops, groups=Math.ceil(ops.length/8);
  for(let i=0;i<groups;i++) {
    const group=ops.slice(i*8,i*8+8);
    const row=document.createElement("div");
    row.className="code-row";
    row.innerHTML='<span class="offset">'+pad(i*8+1)+'</span>'+group.map((op,k)=>'<button data-pc="'+(i*8+k)+'" title="Instruction '+(i*8+k+1)+' · '+op.name+'" aria-label="Instruction '+(i*8+k+1)+', '+op.name+'">'+op.hex+'</button>').join("")+
      '<button class="ascii" title="Jump to output '+(i+1)+'" aria-label="Jump to output '+(i+1)+'"></button>';
    $(".ascii",row).onclick=()=>player.seek(group.at(-1).end);
    $("#listing").append(row);
  }
  const blocks=$$("[data-pc]");
  blocks.forEach((btn,i)=>btn.onclick=()=>player.seek(ops[i].start));
  const ascii=$$(".ascii");
  const letters=$("#letters");
  let format="ASCII",last=-1;
  for(let i=0;i<groups;i++) {
    const key=document.createElement("button");
    key.setAttribute("aria-label","Seek to the end of byte "+(i+1));
    key.onclick=()=>player.seek(ops[Math.min((i+1)*8,ops.length)-1].end);
    letters.append(key);
  }
  function output(done) {
    const result=s.output.slice(0,done);
    const byte=Math.floor(Math.max(0,done-1)/8);
    const bytes=result.slice(byte*8,byte*8+8);
    for(let i=0;i<groups;i++) {
      const value=result.slice(i*8,i*8+8), full=value.length===8;
      const key=letters.children[i];
      key.textContent=full?(format==="ASCII"?chunk(value):fmtBits(value)):"·";
      key.setAttribute("aria-label",full?"Byte "+(i+1)+", hex "+fmtBits(value)+". Jump to this output.":"Jump to byte "+(i+1));
      key.title=full?"Byte "+(i+1)+" · "+value+" · 0x"+fmtBits(value):"Jump to sample "+Math.min((i+1)*8,ops.length);
      key.className=(full?"printed ":"")+(byte===i?"current":"");
      ascii[i].textContent=full?chunk(value):"·";
      ascii[i].title=key.title;
    }
    letters.classList.toggle("hex",format==="HEX");
    letters.scrollLeft=Math.max(0,letters.children[byte].offsetLeft-letters.offsetLeft-letters.clientWidth/2);
    $("#binary").innerHTML=digits(bytes);
    $("#out-count").textContent=done+" / "+ops.length+" bits";
    $("#byte").textContent="Byte "+(byte+1)+" / "+groups;
    $("#log").innerHTML=ops.slice(0,done).map((op,i)=>'<tr><td>'+(i+1)+'</td><td>'+op.hex+'</td><td>'+op.end+'</td><td>'+op.before+'</td><td>'+op.after+'</td><td>'+op.after[1]+'</td></tr>').join("");
  }
  $("#format").onclick=()=>{
    format=format==="ASCII"?"HEX":"ASCII";
    $("#format").innerHTML=format+" "+icon("down",12);
    output(s.completed(player.tick));
  };
  function update(s,t) {
    const done=s.completed(t),pc=Math.min(ops.length-1,done),op=ops[pc],end=t===s.end;
    if(last!==done) {
      output(done);last=done;
      blocks.forEach((btn,i)=>{btn.className=i<done?"executed":i===pc?"selected":"";});
      $("#position").textContent=end?"Complete":pad(pc+1)+" / "+pad(ops.length);
      $("#gate").innerHTML='<b>'+op.hex+'</b><strong>'+op.name+'</strong><span>'+op.formula+'</span> '+icon("arrow",17);
      $("#gate").href=navTo("instructions",{op:op.hex,ab:op.before});
      const pair=end?op.after:op.before;
      $("#ab").innerHTML=Array.from(pair,(n,i)=>'<div><span>'+("AB"[i])+'</span><b>'+n+'</b></div>').join("");
    }
    drawPulses($("#pulses"),op,t);
    const exact=t===op.start||end;
    $("#sample-time").textContent=(exact?"At tick ":"Last read · ")+(end?t:op.start);
    $("#physical").innerHTML=Array.from(s.read(t,1-t,8),(b,i)=>'<span class="'+(exact&&"10A1AA0B"[i].match(/[AB]/)?"operand":"")+'">'+b+'<small>'+("10A1AA0B"[i])+'</small></span>').join("");
    $("#word-state").textContent=(exact?"Valid code":"Between reads")+" · sites "+(1-t)+" to "+(8-t)+". "+(exact?"Both bits can be decoded here.":"The next read is at tick "+op.end+".");
  }
  player=new Player(s,update,11);
  const tick=Number(params.get("t"));
  if(Number.isFinite(tick)) player.seek(tick);
  $("#preset").onchange=e=>{
    const preset=defaults[Number(e.target.value)];
    if(preset)go(navTo("simulator",{code:preset[1],ab:preset[2]}));
  };
  $("#edit").onclick=()=>edit(s);
  $("#guide").onclick=()=>runInfo(s);
  $("#share").onclick=()=>share(navTo("simulator",{code:s.code,ab:s.input,t:player.tick}));
  bindBits($("#start-bits"),ab=>go(navTo("simulator",{code:s.code,ab})));
  if(!params.size&&!reduceMotion.matches)player.play();
}

function transitions(op,ab) {
  const y=i=>23+i*43;
  const order=INPUTS.map((_,i)=>i).sort((i,j)=>Number(INPUTS[i]===ab)-Number(INPUTS[j]===ab));
  return '<svg class="map" role="img" aria-label="Transitions of all four register states" viewBox="0 0 288 175">'+
    order.map(i=>{
      const j=INPUTS.indexOf(expected(op,INPUTS[i]));
      const on=INPUTS[i]===ab;
      return '<g stroke="'+(on?"#a7f866":"#5c717f")+'" stroke-width="'+(on?2.5:1.5)+'" fill="none">'+
        '<path d="M57 '+y(i)+' C 145 '+y(i)+' 143 '+y(j)+' 228 '+y(j)+'"/><path d="M220 '+(y(j)-5)+'l8 5-8 5"/></g>';
    }).join("")+
    INPUTS.map((v,i)=>[v===ab,v===expected(op,ab)].map((active,k)=>
      '<g transform="translate('+(k?231:1)+' '+(y(i)-16)+')"><rect width="55" height="32" rx="5" fill="'+(active?"#243a22":"#141e28")+'" stroke="'+(active?"#a7f866":"#364553")+'"/><text x="27" y="21" text-anchor="middle" fill="'+(active?"#a7f866":"#e9eff4")+'">'+v+'</text></g>').join("")).join("")+'</svg>';
}
function instructions(params) {
  const code=params.get("op")?.toUpperCase();
  const g=GATES.find(g=>g.hex===code)??GATES[7];
  const ab=INPUTS.includes(params.get("ab"))?params.get("ab"):"11";
  const s=program(g.hex,ab),op=s.ops[0];
  main.innerHTML=intro("Instruction explorer","Choose a gate and two input bits. Follow the pulses until the register can be read again.",shareButton)+
    '<div class="opcodes" role="group" aria-label="All 16 instructions">'+GATES.map(o=>'<a href="'+navTo("instructions",{op:o.hex,ab})+'" '+(g===o?'aria-current="true"':'')+'><b>'+o.hex+'</b><span>'+o.name+'</span></a>').join("")+'</div>'+
    '<section class="bench gate-lab"><div class="bar"><h2><b class="hex-code">'+g.hex+'</b> '+g.name+'</h2><div class="row inputs"><span class="muted">Input</span>'+pairToggles(ab)+'</div><button id="add" class="outline">'+icon("program")+'Open in simulator</button></div>'+
    '<div class="workspace">'+stage()+'<aside class="monitor"><div class="lesson"><h3>What it does</h3><h2 class="formula">B′ = '+g.formula+'</h2><span class="mono">A′ = '+g.aux+'</span><p>'+g.description+'</p></div>'+
    '<div class="lesson"><div class="row spread"><h3>Pulse sequence</h3></div><div id="pulses"></div>'+
    '<div id="raw" class="binary"></div><div class="row spread"><span class="minor" id="coords"></span><b id="decoded" class="mono"></b></div></div></aside></div>'+controls()+'</section>'+
    '<div class="columns"><section class="card"><h2>Truth table</h2><p>Choose any row to load its inputs.</p><table class="truth"><thead><tr><th>A</th><th>B</th><th>A′</th><th>B′</th><th>Simulate</th></tr></thead><tbody>'+
    INPUTS.map(v=>'<tr class="'+(v===ab?'picked':'')+'">'+Array.from(v+expected(g.hex,v),b=>'<td>'+b+'</td>').join("")+'<td><a aria-label="Load '+v+'" href="'+navTo("instructions",{op:g.hex,ab:v})+'">'+icon("play",15)+'</a></td></tr>').join("")+
    '</tbody></table></section><section class="card"><h2>State transitions</h2><p>Each arrow connects one input AB to its next A′B′.</p>'+transitions(g.hex,ab)+'</section></div>'+
    '<section class="card deep"><h2>Under the hood</h2><details><summary>Where the hexadecimal code comes from</summary><p>Read the truth table in the order 00, 10, 01, 11. The result B′ is bit <code>A + 2B</code> of the hex digit. For '+g.name+' the bits from low to high are <code>'+INPUTS.map(v=>expected(g.hex,v)[1]).join(" ")+'</code>. Read in reverse, that is binary <code>'+parseInt(g.hex,16).toString(2).padStart(4,"0")+'</code>, or hex <code>'+g.hex+'</code>.</p></details>'+
    '<details><summary>From pulses to physical cells</summary><p>The incoming digits <code>'+g.pulses+'</code> specify pairs of purple cells, one pair per tick. Each pair (u, v) is encoded as u + 2v. The green region is the eight-cell data word <code>10A1AA0B</code> at the start and end. It moves left one site per tick.</p><p>The last row shows the register after the final pulse. To inspect a single update, select a cell. Its three parents light up in the preceding row.</p></details>'+
    '<details><summary>Lean proof for every input and every program</summary><p>The kernel checks all 64 opcode and input combinations. A separate induction proves the complete data word and the readiness of the remaining program after every prefix.</p>'+proof("Register","Register.table")+proof("Register","Register.computer")+'</details></section>';
  player=new Player(s,(s,t)=>{
    drawPulses($("#pulses"),op,t);
    $("#raw").innerHTML=digits(s.read(t,1-t,8));
    $("#coords").textContent="Sites "+(1-t)+" … "+(8-t);
    $("#decoded").textContent=t===0?"AB = "+ab:t===s.end?"A′B′ = "+s.state(t):"In progress";
  },1.7);
  bindBits($(".inputs"),ab=>go(navTo("instructions",{op:g.hex,ab})));
  $$(".truth tbody tr").forEach(tr=>tr.onclick=e=>{
    if(!e.target.closest("a"))go($("a",tr).hash);
  });
  $("#add").onclick=()=>go(navTo("simulator",{code:g.hex,ab}));
  $("#share").onclick=()=>share(navTo("instructions",{op:g.hex,ab,t:player.tick}));
  if(params.has("t")) player.seek(+params.get("t")||0);else if(!reduceMotion.matches)player.play();
}

function basicCircuit(params,key) {
  const demo=experiments[key];
  let input=params.get("bits")??demo.bits;
  let gate=Number(params.get("gate")??6),s;
  try {s=experiment(key,input,gate);}catch(e){input=demo.bits;gate=6;s=experiment(key,input,gate);notice(e.message);}
  main.innerHTML=intro("Circuits","Choose a circuit, set the inputs and step through the physical cells.",shareButton)+
    '<section class="bench demo"><div class="bar"><h2>'+demo.title+'</h2><form id="demo-input" class="row">'+
    (key==="unary"?'<label class="preset"><select id="fold" aria-label="Fold gate">'+GATES.map((g,i)=>'<option value="'+i+'" '+(i===gate?"selected":"")+'>'+g.hex+' · '+g.name+'</option>').join("")+'</select>'+icon("down",14)+'</label>':"")+
    '<label for="bits">'+(demo.label??"Input")+'</label><input id="bits" inputmode="numeric" maxlength="64" autocomplete="off" value="'+input+'"><button class="outline">Load</button></form></div>'+
    '<div class="workspace">'+stage(...demo.keys)+'<aside class="monitor"><div class="lesson"><h3 id="read-title"></h3><div id="read-value" class="formula"></div><div id="reading"></div></div>'+
    '<div class="lesson"><h3>What to watch</h3><p>'+demo.hint+'</p></div></aside></div>'+controls("checkpoint")+'</section>'+
    '<section class="card deep"><h2>'+demo.head+'</h2><p>'+demo.text+'</p><details><summary>Read the math and Lean proof</summary><p>'+demo.math+'</p>'+demo.sources.map(([file,thm])=>proof(file,thm)).join("")+'</details></section>';
  $("#demo-input").onsubmit=e=>{
    e.preventDefault();
    const next=$("#bits").value, g=Number($("#fold")?.value??6);
    try {experiment(key,next,g);}catch(e){notice(e.message);return;}
    go(navTo("circuits",{demo:key,bits:next,gate:g}));
  };
  player=new Player(s,(s,t)=>{
    const [title,value,note]=s.observe(t);
    $("#read-title").textContent=title;$("#read-value").textContent=value;$("#reading").textContent=note;
  },demo.rate);
  $("#share").onclick=()=>share(navTo("circuits",{demo:key,bits:input,gate,t:player.tick}));
  if(params.has("t"))player.seek(+params.get("t")||0);else if(!reduceMotion.matches)player.play();
}

let current,templates,packets,clockSpecs,pingSpec;
const circuitGroups=[
  ["Feedback",[
    ["queue","NAND queue"],["loop","One-bit loop"],["moving","Moving register"],
    ["packets","Packet machines"],["weighted","Signed counter"],["wake","Gate memory"],
    ["clocks","Clock control"],["storage","Readback"],["growth","Growing memory"],["counters","Two counters"],
    ["ping","Four readings"]
  ]],
  ["Logic",[...Object.entries(experiments).map(([id,entry])=>[id,entry.title]),["programs","Programs"]]]
];
function circuitTabs(selected) {
  const links=document.createElement("div");
  links.className="circuit-tabs";
  links.innerHTML=circuitGroups.map(([name,items])=>
    `<div class="experiment-links" role="group" aria-label="${name}"><span>${name}</span>`+
    items.map(([key,title])=>`<a href="#circuits?demo=${key}" ${key===selected?'aria-current="true"':""}>${title}</a>`).join("")+
    "</div>").join("");
  const choose=document.createElement("label");
  choose.className="small-lab";
  choose.innerHTML='Circuit <span class="preset"><select aria-label="Circuit">'+
    circuitGroups.map(([name,items])=>`<optgroup label="${name}">`+
      items.map(([key,title])=>`<option value="${key}">${title}</option>`).join("")+"</optgroup>").join("")+
    '</select>'+icon("down",14)+'</span>';
  const select=$("select",choose);
  select.value=selected;
  select.onchange=()=>go(navTo("circuits",{demo:select.value}));
  $(".intro",main).after(links,choose);
  $(".intro .actions",main).prepend(catalog(main,experiments));
}
async function table(name) {
  const response=await fetch(new URL("./"+name+".json",import.meta.url));
  if(!response.ok)throw new Error(name+" data unavailable");
  return response.json();
}
async function circuits(params) {
  const url=location.href, demo=params.get("demo"), ui={main,params,share,navTo,shareButton,intro};
  try {
    if(Object.hasOwn(experiments,demo))basicCircuit(params,demo);
    else if(demo==="ping"){
      if(!pingSpec)main.innerHTML='<p class="intro" role="status">Loading the column traces…</p>';
      pingSpec??=await table("ping");
      if(location.href!==url)return;
      player=pingView({...ui,go,spec:pingSpec});
    }
    else if(demo==="counters")player=counterView(ui);
    else if(demo==="loop")player=loopView(ui);
    else if(demo==="moving")player=movingView(ui);
    else if(demo==="clocks"||demo==="programs"||demo==="storage"||demo==="growth"){
      if(!clockSpecs)main.innerHTML='<p class="intro" role="status">Loading the clock packets…</p>';
      clockSpecs??=await Promise.all([packets??table("packets"),table("phase-latch"),table("clock4")]);
      const [models,latch,four]=clockSpecs;
      packets??=models;
      if(location.href!==url)return;
      player=clockView({...ui,demo,spec:{trit:models.trit,latch,four}});
    }else if(["packets","weighted","wake"].includes(demo)){
      if(!packets)main.innerHTML='<p class="intro" role="status">Loading the command packets…</p>';
      packets??=await table("packets");
      if(location.href!==url)return;
      player=({weighted:weightedView,packets:packetView,wake:wakeView})[demo]({...ui,packets});
    }else{
      if(!templates)main.innerHTML='<p class="intro" role="status">Loading the queue templates…</p>';
      templates??=await table("queues");
      if(location.href!==url)return;
      player=feedback({...ui,templates,go});
    }
    circuitTabs(circuitGroups.some(([,items])=>items.some(([id])=>id===demo))?demo:"queue");
  } catch(error) {
    if(location.href!==url)return;
    main.innerHTML='<div class="intro"><p role="alert">Could not load the circuit. Please reload to try again.</p><a class="outline" href="https://github.com/skryl/rule30">Read the research →</a></div>';
    console.error(error);
  }
}
async function structures(params){
  const url=location.href;
  main.innerHTML='<p class="intro" role="status">Loading the structures…</p>';
  try{
    clockSpecs??=await Promise.all([packets??table("packets"),table("phase-latch"),table("clock4")]);
    templates??=await table("queues");
    if(location.href!==url)return;
    const [models,latch,four]=clockSpecs;
    packets??=models;
    player=structureBrowser({main,params,share,shareButton,intro,
      model:{packets,trit:models.trit,latch,four,queues:templates}});
  }catch(error){
    if(location.href!==url)return;
    main.innerHTML='<div class="intro" role="alert">Could not load the structures. Reload the page to retry.</div>';
    console.error(error);
  }
}
function route() {
  if (location.hash==="#content") {main.focus();return;}
  modal.close();
  const [slug,query]=location.hash.slice(1).split("?");
  const legacy=slug==="feedback"||slug==="experiments";
  const page=legacy?"circuits":["simulator","instructions","circuits","structures","proof"].includes(slug)?slug:"simulator";
  const params=new URLSearchParams(query);
  if(page==="proof"&&current==="proof"){
    player.jump(params);
    return;
  }
  player?.dispose();player=null;
  if(legacy) {
    if(slug==="experiments"&&!params.has("demo")&&(params.has("bits")||params.has("t")))params.set("demo","nand");
    history.replaceState(null,"","#circuits"+(params.size?"?"+params:""));
  }
  const active=$('nav a[href="#'+page+'"]');
  for (const a of $$("nav a")) if(a===active)a.setAttribute("aria-current","page");else a.removeAttribute("aria-current");
  document.title="Rule 30 Lab · "+active.textContent;
  if(page==="proof"){
    main.innerHTML=roadmap();
    player=showProofs(main,params);
  }else{
    ({simulator,instructions,circuits,structures})[page](params);
    if(page!==current||page==="circuits"&&params.has("demo")&&!params.has("t"))window.scrollTo(0,0);
  }
  current=page;
}
$("a.skip").onclick=e=>{e.preventDefault();main.focus();};
window.addEventListener("hashchange",route);
route();
