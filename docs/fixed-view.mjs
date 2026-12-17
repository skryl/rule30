import {researchPath} from "./research-links.mjs";
import {examples} from "./bobbin-machine.mjs";
import {fixedProgram,quietRows} from "./fixed-program.mjs";
import {fixedOrbit} from "./program-orbit.mjs";
import {programPanel,programPlayer,ruleMonitor,showRules,liveStrip,showQueue,count} from "./program-view.mjs";

const choices=[
  [["x0","Run to empty · 010000"],["y0","Loop forever · 001000"],
    ...["00","01","10","11"].map(s=>["nand"+s,"NAND · "+s]),["limited","Custom · at most two ones"]],
  [["parity","Parity · halt on 1"],["even","Parity · loop on 0"],["flag","Generated flag · 011"],["quiet","No flag · 000"],["late","Late listener"],
    ["predict-xor","Predict a halt · XOR"],["predict-or","Predict a halt · OR"]]
];
export const direct=(alt,id)=>choices[+alt].some(([key])=>key===id);
export const readerKey=(alt,id)=>direct(alt,id)?"reader-"+id:id;
export function exampleModes(alt,physical){
  const machine=alt?"eight":"bobbin";
  return `<div class="run-modes" aria-label="Program type">
    <a ${physical?'aria-current="page"':""} href="#simulator?computer=${machine}&run=${alt?"parity":"x0"}">No external reader</a>
    <a ${!physical?'aria-current="page"':""} href="#simulator?computer=${machine}&run=${alt?"a2":"x0&view=reader"}">External reader</a>
  </div>`;
}
export function programMenu(alt){
  const option=([id,title])=>`<option value="${id}">${title}</option>`;
  const assisted=examples.filter(e=>!!e[5]===alt).map(([id,title,desc])=>[readerKey(alt,id),title+" · "+desc]);
  if(!alt)assisted.push(["custom","Custom · five rules"]);
  return `<label class="run-picker"><span>Program &amp; input</span>
    <select id="bb-choice" aria-label="Choose a program and input">
      <optgroup label="Fixed sites · no external reader">${choices[+alt].map(option).join("")}</optgroup>
      <optgroup label="External reader · full command trace">${assisted.map(option).join("")}</optgroup>
    </select></label>`;
}
export function fixedLink(ui,id,options={}){
  const assisted=id.startsWith("reader-");
  return ui.navTo("simulator",{computer:ui.computer,run:id.replace(/^reader-/,""),...(assisted?{view:"reader"}:{}),...options});
}
const max=(n,value)=>Math.min(n,Math.max(0,Math.trunc(+value)||0));
export function fixedView(ui,id){
  const {main,params,share,shareButton,intro,computer}=ui,alt=computer==="eight";
  const input=params.get("bits"),custom=alt||id==="limited",xor=id==="predict-xor";
  const parity=id==="parity"||id==="even";
  const valid=parity?/^[01]$/:!alt?/^0*(?:10*){0,2}$/:xor?/^[01]{2}$/:/^[01]{1,6}$/;
  const run=fixedProgram(id,custom&&input!==null&&input.length<=512&&valid.test(input)?input:undefined,params.has("after")?Number(params.get("after")):undefined);
  const {sim,trace,events,alarm,word,detector}=run;
  const linked=events.some(e=>e.k>0),rounds=!!trace.frames;
  const late=id==="late";
  function eventEnd(){
    let k=events.at(-1).k;
    if(id==="x0"||parity&&trace.halted)k=trace.end;
    return {tick:alarm??sim.end,site:detector,width:run.window??1,title:alarm===null?"Preview end":run.report,k};
  }
  events.push(eventEnd());
  const orbit=fixedOrbit(sim,alarm,events,detector);
  orbit.pauseAtSamples=580;
  if(late){
    orbit.regions=()=>[[-4,7,"data"]];
    orbit.watchWindow=()=>null;
  }
  if(parity)orbit.watchWindow=t=>alarm===t?{site:2,first:t-12,lag:12}:null;
  orbit.maxCols=sim.maxCols;orbit.maxRows=sim.maxRows;
  const $=id=>main.querySelector("#"+id);
  const quick=alt?choices[1]:choices[0].slice(0,2);
  const other=alt?"a2":id==="limited"?"custom":"reader-"+id;
  const altUrl=fixedLink(ui,other,id==="limited"?{bits:word}:{});
  const action=alt?"Open a full example with an external reader":"Run this input with an external reader";
  main.innerHTML=intro("","",'<a class="plain" href="#proof?route=tags">Universality</a>'+shareButton)+`
  <div class="bb run-fixed"><section class="card bb-program">
    ${exampleModes(alt,true)}
    <div class="bb-filter">
      ${programMenu(alt)}
      <div class="bb-options">${quick.map(([key,title])=>
        `<button data-fixed="${key}" aria-pressed="${id===key}">${title.split(" · ").at(-1)}</button>`).join("")}</div>
      <form id="bb-input" ${custom?"":"hidden"}>
        <label for="bb-bits">${alt?"Input":"Initial bits"}</label><input id="bb-bits" type="text" inputmode="numeric" maxlength="${parity?1:alt?xor?2:6:512}" autocomplete="off" spellcheck="false" pattern="${valid.source}" title="${parity?"Enter one binary digit":alt?xor?"Enter two binary digits":"Use one to six binary digits":"Use up to 512 digits with at most two ones"}">
        ${late?`<label for="run-from">From tick</label><input id="run-from" type="number" min="0" max="${run.limit}" required value="${run.listen}">`:""}
        <button class="outline">Load</button>
      </form>
    </div>
    <p id="bb-intent">${run.intent}</p>
    ${programPanel(ruleMonitor+`<div class="run-sensor">
      <h3>${late?"Sites −4 to 2 · current row":"Site "+detector+" · last 16 ticks"}</h3>
      <div id="bb-trace"></div><strong id="bb-alarm"></strong>
      <small>${run.condition}</small>
    </div>`,true)}
    <div class="bb-options run-events">${events.map(({tick,title},i)=>
      `<button data-bt="${tick}" data-index="${i}">${title} · ${count(tick)}</button>`).join("")}</div>
    ${liveStrip}
    <div class="run-compare">
      <button class="outline" aria-label="Previous source state" id="ref-prev">←</button>
      <label for="ref-range">${rounds?"Round":"Command"} <b id="ref-step">0</b> / ${count(trace.end)}</label>
      <input type="range" id="ref-range" min="0" max="${trace.end}" value="0">
      <button class="outline" aria-label="Next source state" id="ref-next">→</button>
      <button id="ref-sync" class="outline">${linked?"Follow milestones":"Reset queue"}</button>
    </div>
    ${late?`<details class="run-inspect"><summary>Which seven-bit patterns are quiet?</summary>
    <p>The repeating background produces 11 possible words. The test ignores their order. A single other word is enough to trigger a report.</p>
    <code>${quietRows.join(" · ")}</code></details>`:""}
    <p id="bb-agreement">${run.scope} The queue display never supplies input to the detector.</p>
    <div class="bb-links"><a class="source" href="${altUrl}">${action} →</a>
      <a class="source" href="https://github.com/skryl/rule30/blob/main/${researchPath(run.file)}">Read the proof →</a>
    </div>
  </section></div>`;
  main.querySelector(".pc-level span:last-child").textContent="Fixed-site detector";
  $("pc-observation").textContent="This example uses a fixed detector for a restricted family. The proof for arbitrary two-counter inputs uses a separate current-row reader.";
  main.querySelector(".pc-info > p").textContent="Watch one Rule 30 run. The detector checks fixed sites. Jump to an event or step through the queue below.";
  $("bb-choice").value=id;
  $("bb-choice").onchange=e=>{location.hash=fixedLink(ui,e.target.value);};
  main.querySelectorAll("[data-fixed]").forEach(b=>b.onclick=()=>{location.hash=fixedLink(ui,b.dataset.fixed);});
  $("bb-bits").value=word;
  $("bb-input").onsubmit=e=>{
    e.preventDefault();
    const bits=$("bb-bits").value;
    if(!valid.test(bits))return;
    const target=parity?(bits==="1"?"parity":"even"):(id==="flag"||id==="quiet")?(bits.includes("1")?"flag":"quiet"):id;
    const hash=fixedLink(ui,target,{bits,...(late?{after:$("run-from").value}:{})});
    if(location.hash===hash){separate=false;last=-1;view.seek(0);}
    else location.hash=hash;
  };
  const buttons=[...main.querySelectorAll("[data-index]")];
  let chosen=0,last=-1,separate=params.has("ref"),ref=max(trace.end,params.get("ref"));
  function queue(k){
    ref=k;
    const q=trace.at(k);
    showRules(main,trace.rules,q,false);
    const heading=rounds?"Round":"Command";
    const text=!q.length?"Queue exhausted.":rounds?
      (k<trace.end?"At a round boundary.":trace.terminal?"The terminal record repeats.":"The queue has returned to a previous state."):
      k===trace.end?"Preview limit reached.":`Pop ${q.head}. ${q.append?"Append "+count(q.append.length)+" bits.":"Append nothing."}`;
    $("run-queue-title").textContent=linked&&!separate?"Queue at this milestone":"Source queue · independent clock";
    showQueue(main,q,`${heading} ${count(k)} · ${text}`);
    $("ref-range").value=k;
    $("ref-step").textContent=count(k);
    $("ref-prev").disabled=k===0;
    $("ref-next").disabled=k===trace.end;
    $("ref-sync").disabled=!separate&&k===events[last]?.k;
  }
  const view=programPlayer(main,(index,t)=>{
    const hit=alarm!==null&&t>=alarm;
    if(index!==last){
      last=index;
      if(events[chosen]?.tick!==events[index].tick)chosen=index;
      buttons.forEach((b,i)=>b.setAttribute("aria-pressed",i===chosen));
      queue(separate?ref:events[chosen].k);
    }
    const seen=events[chosen],same=seen.tick===t;
    const waiting=late&&t<run.listen;
    $("run-status").textContent=waiting?"Before listener starts":hit?run.report:t===sim.end?"Preview end":"Listening";
    $("bb-alarm").textContent=waiting?"Listen from tick "+count(run.listen):hit?`${run.report} at tick ${count(t)}`:t===sim.end?(late?run.other:`${run.other} · proved`):"Waiting for a signal";
    const start=Math.max(0,t-15);
    $("bb-trace").innerHTML=late?Array.from(sim.read(t,-4,7),b=>
      `<span class="${hit?"hit":b==="1"?"high":""}">${b}</span>`).join(""):Array.from({length:t-start+1},(_,i)=>{
      const u=start+i,v=sim.cell(u,detector),hot=hit&&(u===alarm||u===alarm-run.lag);
      return `<span class="${hot?"hit":v?"high":""}">${v}</span>`;
    }).join("");
    const site=same?seen.site:run.camera?.(t)??detector;
    const width=same?seen.width:run.window??1;
    const value=sim.read(t,site,width);
    $("run-caption").textContent=`${same?seen.title:site===detector?"Detector":"Register path"} · site ${count(site)}${width>1?"–"+count(site+width-1):""} · ${value}`+
      (rounds?` · reference at −137 is ${sim.cell(t,-137)} · output ${sim.read(t,-1,8)}`:"");
  });
  // The camera can inspect a moving head. It never drives the detector.
  const center=orbit.center.bind(orbit);
  orbit.center=run.camera??(t=>{
    const e=events[chosen].tick===t?events[chosen]:events.find(e=>e.tick===t);
    return e?e.site:center(t);
  });
  for(const [i,b] of buttons.entries())b.onclick=()=>{
    chosen=i;last=-1;separate=false;view.seek(events[i].tick);
  };
  function inspect(k){view.pause();separate=true;queue(max(trace.end,k));}
  $("ref-range").oninput=e=>inspect(+e.target.value);
  $("ref-prev").onclick=()=>inspect(ref-1);
  $("ref-next").onclick=()=>inspect(ref+1);
  $("ref-sync").onclick=()=>{separate=false;queue(events[chosen].k);};
  $("share").onclick=()=>{
    view.pause();
    share(fixedLink(ui,id,{...(custom?{bits:word}:{}),...(late?{after:run.listen}:{}),t:view.tick(),...(separate?{ref}:{})}));
  };
  view.load(orbit,run.rate,max(orbit.end,params.get("t")));
  return view;
}
