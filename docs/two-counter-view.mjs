import {$,$$,icon,Player,stage,controls} from "./player.mjs";
import {twoCounter,counterModes,instructions} from "./two-counter-engine.mjs";
import {counterRevision} from "./two-counter-notes.mjs";
import {proof} from "./research.mjs";

const integer=(v,fallback)=>/^\d{1,5}$/.test(v)&&Number(v)<=65535?Number(v):fallback;
const digits=value=>[...value].map(bit=>`<b>${bit}</b>`).join("");
const seek=(t,label)=>`<button type="button" class="jump" data-count-t="${t}"><span>${label}</span><b>t ${t}</b>${icon("right",14)}</button>`;

function report(s,t){
  const word=s.window(t);
  $("#count-window").innerHTML=digits(word);
  $("#count-window").classList.toggle("matched",word===s.pattern);
  $("#count-status").textContent=word===s.pattern?"Match now":
    s.hits[0]<t?`Hit at ${s.hits[0]}`:t>s.turn?"Silent forever":"No hit yet";
  $("#count-now").textContent=`Tick ${t} · sites ${s.site}–${s.site+s.pattern.length-1}`;
  const sample=s.records.findLast(r=>r.t<=t);
  for(const button of $$("[data-count-record]"))
    button.setAttribute("aria-current",String(+button.dataset.countRecord===sample.t));
  $("#count-sample").textContent=t<s.turn?"The two signals are still forming.":
    t===s.turn?`Read X zero = ${s.controls[0]} and Y positive = ${s.controls[1]}.`:
    `The gate received ${s.sent.join("")}. Site ${s.site+s.pattern.length-1} became ${s.cell(s.turn+1,s.site+s.pattern.length-1)}.`;
}

function monitor(s){
  const edit=(key,label)=>`<button type="button" class="outline" data-count-edit="${key}"
    aria-pressed="${s.edit.includes(key)}">Flip ${label}</button>`;
  return `<div class="count-window">
      <div class="row spread"><h3 id="count-now"></h3><strong id="count-status"></strong></div>
      <div class="row"><div class="count-digits" id="count-window"></div>
        <span>Target <code>${s.pattern}</code></span></div>
    </div>
    <div class="count-records">
      <h3>Decoded instructions</h3>
      <div class="count-record minor"><span>Tick</span><span>Label · operation</span><span>X</span><span>Y</span></div>
      ${s.records.map(r=>`<button type="button" class="count-record" data-count-record="${r.t}" data-count-t="${r.t}">
        <span>${r.t}</span><span>${r.pc} · ${instructions[r.pc]}</span><span>${r.x}</span><span>${r.y}</span></button>`).join("")}
    </div>
    <div class="count-compare">
      <h3>${s.edit==="none"?"Ordinary run":"Edited copy"} · tick ${s.turn}</h3>
      <p id="count-sample"></p>
      <div class="row">${edit("x","X exit")}
        ${s.mode==="joint"?edit("y","Y flag"):""}
        ${s.edit!=="none"?'<button type="button" class="count-reset" data-count-edit="none">Reset</button>':""}</div>
    </div>`;
}

function details(s){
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
      <a class="source" href="#proof?route=counters">Two-counter proofs and open steps →</a>
    </section>`;
}

export function counterView({main,params,share,navTo,shareButton,intro}){
  const mode=Object.hasOwn(counterModes,params.get("mode"))?params.get("mode"):"joint";
  const options=mode==="joint"?["x","y","xy"]:["x"];
  let s=twoCounter(mode,integer(params.get("x"),3),integer(params.get("y"),0),
    options.includes(params.get("edit"))?params.get("edit"):"none");
  const field=(label,value)=>`<label>${label} <input type="number" id="count-${label.toLowerCase()}" inputmode="numeric"
    min="0" max="65535" step="1" required value="${value}"></label>`;
  main.innerHTML=intro("Two counters","Follow two tests from the instruction label to a stationary halt signal.",shareButton)+`
    <section class="bench count-bench">
      <div class="bar">
        <label class="preset"><select id="count-mode" aria-label="Counter layout">
          ${Object.entries(counterModes).map(([k,title])=>`<option value="${k}" ${k===mode?"selected":""}>${title}</option>`).join("")}
        </select>${icon("down",14)}</label>
        <form id="count-input" class="row">${field("X",s.x)}${field("Y",s.y)}<button class="outline">Load</button></form>
      </div>
      <div class="workspace">${stage("Controls","Detector",false)}<aside class="monitor">${monitor(s)}</aside></div>
      ${controls("instruction")}
    </section>
    <div class="columns count-lessons">${details(s)}</div>`;
  const player=new Player(s,report,4);
  const link=()=>navTo("circuits",{demo:"counters",mode:s.mode,x:s.x,y:s.y,edit:s.edit,t:player.tick});
  const load=(next,t)=>{
    player.pause();
    s=next;
    $(".count-bench .monitor").innerHTML=monitor(s);
    $(".count-lessons").innerHTML=details(s);
    player.load(s,t);
    history.replaceState(null,"",link());
  };
  $("#count-mode").onchange=e=>{
    const next=twoCounter(e.target.value,s.x,s.y);
    load(next,next.turn);
  };
  $("#count-input").onsubmit=e=>{
    e.preventDefault();
    load(twoCounter(s.mode,+$("#count-x").value,+$("#count-y").value),0);
  };
  const click=e=>{
    const jump=e.target.closest("[data-count-t]");
    if(jump){player.pause();player.seek(+jump.dataset.countT);return;}
    const button=e.target.closest("[data-count-edit]");
    if(!button)return;
    const k=button.dataset.countEdit;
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
