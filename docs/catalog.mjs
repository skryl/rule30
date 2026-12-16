import {finder,bindList,normalize,words,includes,asText} from "./finder.mjs";
import {counterModes} from "./two-counter-engine.mjs";
import {growthRevision} from "./growth-notes.mjs";
import {icon} from "./player.mjs";
// Use the same group definitions for direct links and the simulator menus.
import {groups,newGroups} from "./clock-view.mjs";
import {storage} from "./storage-engine.mjs";
import {programs} from "./program-engine.mjs";
import {modes} from "./clock-engine.mjs";
import {storageTitles} from "./storage-notes.mjs";

const url=(d,key,value)=>"#circuits?demo="+d+(key?"&"+key+"="+value:"");
const modesOf=(d,options,keys=Object.keys(options),param="mode")=>
  keys.map(k=>[url(d,param,k),Array.isArray(options[k])?options[k][0]:options[k],storageTitles[k]?.[0]]);
const families=(d,sections)=>Object.entries(sections).map(([label,list])=>[label,modesOf(d,storage,list)]);

export function circuitSections(experiments){
  return [
    ["Start here",[
      [url("ping"),"Four readings, one column","Marked commands at a stationary cell"],
      [url("queue","n",2),"Two-slot NAND queue"],[url("queue","n",3),"Three-slot NAND queue"],
      [url("queue","n",4),"Four-slot NAND queue"],[url("loop"),"One-bit loop"]]],
    ["Two-counter machines",[...modesOf("counters",counterModes),
      [url("counters","mode","nine&x=2&y=0&t=1157"),"Move two units into Y"],
      [url("counters","mode","fixed&x=3&y=1&t=12"),"Read a digit at one cell"],
      [url("counters","mode","fixed&x=3&y=1&edit=w1&t=585"),"Hear a changed gate"]]],
    ...families("growth",newGroups),
    ...families("storage",groups),
    ["Clock control",modesOf("clocks",modes)],
    ["Moving register",modesOf("moving",{counter:"Down counter",cnot:"Controlled flip",program:"Mixed program",three:"Three-bit gate",toffoli:"Toffoli"})],
    ["Packet machines",modesOf("packets",{cycle:"Three-state counter",trit:"Trit register",bit:"Bit register",nand:"NAND fold"},undefined,"machine")],
    ["Signed counter",modesOf("weighted",{counter:"Displacement",probes:"Two probes",packets:"Packet timing",square:"One probe",phase:"Phase NAND"})],
    ["Gate memory",modesOf("wake",{bank:"16 gates",nand:"NAND link",right:"Rightward link"})],
    ["Logic",Object.entries(experiments).map(([k,e])=>[url(k),e.title])],
    ["Programs",modesOf("programs",programs)],
  ];
}
export function catalog(main,experiments,choose,selected,params){
  const sections=circuitSections(experiments);
  const extra=[
    ["Growing memory",[
      ["QUAD_COMMAND","Eight recurring instructions"],["QUAD_COMMAND_RECALL","Read after a reset"],
      ["QUAD_COMMAND_PAIR","Two stored bits drive five gates"],["QUAD_PARITY","Parity with a detector"],
      ["QUAD_CARRY","Carry the last result forward"],["QUAD_RISING","Read at increasing addresses"],
      ["COMPASS_PARALLEL","Simultaneous readback"],["FETCH","Copy an operand for later writes"]]],
    ["Signals and timers",[
      ["WATCH_RELAY","Choose a countdown speed"],["WATCH_RELAY_CYCLE","Repeat the countdown"],
      ["QUICK_WAVE","A single cell sends a signal"],["QUICK_JUMP","Remote gate at a station"],
      ["QUICK_TWENTY","Choose two gate timings"],["QUICK_LIFETIME","Keep a result indefinitely"]]],
    ["Programs and arithmetic",[
      ["RING_SCAN","Growing periods and addition"],["TRANSIT_ACTIONS","Classify controlled actions"],
      ["TRANSIT_ENTROPY","Measure physical coverage"],["DUET_CLOCK","Four-state word compiler"],
      ["WATCH_DUET","Repeating two-bit programs"]]]
  ];
  const sources=document.createElement("details");
  sources.className="extra-sources";
  sources.innerHTML=`<summary>More feedback experiments and proofs on GitHub</summary>
    <div class="circuit-index">${extra.map(([label,items])=>`<div>
      <h3>${label}</h3>${items.map(([id,title])=>
        `<a title="Feedback research" href="https://github.com/skryl/rule30/blob/${growthRevision}/${id}.md">${title} ↗</a>`).join("")}</div>`).join("")}</div>`;
  const circuits=sections.flatMap(([group,items])=>items.map(([href,title,info])=>{
    const args=new URLSearchParams(href.split("?")[1]),demo=args.get("demo");
    const topic=category(group,demo),name=normalize(title);
    const text=normalize([title,info,group,topics[topic],demo,args.get("mode"),args.get("machine"),
      topic==="simulation"?"rule110 cellular automaton generation":"",demo==="queue"?"nand fifo":""].join(" "));
    return {href,group,title,info,topic,text,name,demo,args};
  }));
  const browser=document.createElement("section");
  browser.className="structure-lab circuit-browser";
  browser.setAttribute("aria-label","Circuit browser");
  browser.innerHTML=`${finder("circuit",topics,["Rule 110","NAND","Queue","Halt"])}
    <div class="structure-work circuit-work">
      <aside class="structure-list catalog" id="circuit-list" aria-label="Matching circuits">
        <div class="row spread"><h3 id="circuit-count" role="status"></h3>
          <button class="minor" id="circuit-sort">Sort A–Z</button></div>
        <div id="circuit-items"></div>
      </aside>
      <div class="circuit-host" id="circuit-preview"></div>
    </div>`;
  const get=sel=>browser.querySelector(sel),intro=main.querySelector(".intro");
  const host=get(".circuit-host"),field=get("#circuit-search"),list=get("#circuit-items");
  get("#circuit-list").prepend(choose);
  // Keep the existing player (including any seek or edit) and resize its canvas in place.
  host.append(...Array.from(main.children).filter(node=>node!==intro));
  browser.append(sources);
  intro.after(browser);
  bindList(browser,"circuit");
  const carry=pending?.href===location.hash?pending:null;
  pending=null;
  const chosen=params.get("category");
  const simulation=selected==="growth"&&newGroups.Simulation.includes(params.get("mode"));
  let topic=carry?.topic??(Object.hasOwn(topics,chosen)?chosen:simulation?"simulation":"");
  let alpha=carry?.alpha??false;
  field.value=carry?.query??params.get("q")??"";
  const sort=get("#circuit-sort");
  let visible=[];
  function current(){
    const mode=host.querySelector("#c-mode,#moving-mode,#count-mode,#weighted-mode")?.value
      ??host.querySelector('[data-wake-mode][aria-pressed="true"]')?.dataset.wakeMode;
    const values={mode,n:host.querySelector("#size")?.value,machine:host.querySelector("#packet-machine")?.value};
    const family=circuits.filter(c=>c.demo===selected&&Object.entries(values).every(([k,v])=>!c.args.has(k)||c.args.get(k)===v));
    return family.find(c=>c.args.size>2&&Array.from(c.args).every(([k,v])=>params.get(k)===v))??family[0];
  }
  function mark(reveal){
    const active=current();
    list.querySelector("[aria-current]")?.removeAttribute("aria-current");
    const link=list.children[visible.indexOf(active)];
    if(!link)return;
    link.setAttribute("aria-current","true");
    if(reveal){
      const top=link.offsetTop;
      if(top<list.scrollTop||top+link.offsetHeight>list.scrollTop+list.clientHeight)
        list.scrollTop=top-list.clientHeight*.3;
    }
  }
  function render(initial=false){
    const keys=words(field.value),q=normalize(field.value);
    const rank=c=>!q?0:c.name===q?0:c.name.startsWith(q)?1:includes(c.name,keys)?2:3;
    visible=circuits.filter(c=>(!topic||c.topic===topic)&&includes(c.text,keys));
    visible.sort(alpha?(a,b)=>a.title.localeCompare(b.title,"en"):(a,b)=>rank(a)-rank(b));
    browser.querySelectorAll("[data-topic]").forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.topic===topic)));
    get("#circuit-count").textContent=visible.length+(visible.length===1?" circuit":" circuits");
    sort.textContent=alpha?"Sort by purpose":"Sort A–Z";
    list.innerHTML=visible.length?visible.map(c=>`<a data-circuit href="${asText(c.href)}" aria-controls="circuit-preview"${c.info?' title="'+asText(c.info)+'"':""}>
      <span>${asText(c.title)}<small>${asText(c.group)}</small></span>${icon("arrow",15)}</a>`).join(""):
      '<div class="circuit-empty"><p>No matching circuits</p><button class="outline" id="circuit-clear">Show all circuits</button></div>';
    list.scrollTop=initial&&carry?carry.scroll:0;
    mark(initial&&!carry);
    for(const group of sources.querySelectorAll(".circuit-index>div")){
      const prefix=group.querySelector("h3").textContent;
      for(const a of group.querySelectorAll("a"))
        a.hidden=!includes(normalize([prefix,a.textContent,a.title].join(" ")),keys);
      group.hidden=!group.querySelector("a:not([hidden])");
    }
    sources.hidden=!!topic||!sources.querySelector(".circuit-index>div:not([hidden])");
    sources.open=!!q&&!sources.hidden;
  }
  function find(query){
    topic="";field.value=query;render();field.focus({preventScroll:true});
  }
  list.onclick=e=>{
    if(e.target.closest("#circuit-clear"))return find("");
    const a=e.target.closest("a");
    if(!a||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;
    pending={href:a.hash,topic,query:field.value,alpha,scroll:list.scrollTop};
    if(location.hash===a.hash){pending=null;e.preventDefault();host.scrollIntoView({block:"start"});}
  };
  field.oninput=()=>render();
  field.onkeydown=e=>{if(e.key==="Enter"&&!e.isComposing)list.querySelector("a")?.click();};
  browser.querySelectorAll("[data-topic]").forEach(b=>b.onclick=()=>{topic=b.dataset.topic;render();});
  browser.querySelectorAll("[data-find]").forEach(b=>b.onclick=()=>find(b.dataset.find));
  sort.onclick=()=>{alpha=!alpha;render();mark(true);};
  host.addEventListener("change",()=>mark(true));
  host.addEventListener("click",e=>{if(e.target.closest("[data-wake-mode]"))mark(true);});
  get("#circuit-toggle").addEventListener("click",()=>mark(true));
  render(true);
  if(carry&&innerWidth<750)host.scrollIntoView({block:"start"});
}

// Only a click from this list carries its filters across a change of circuit.
// Direct links open at their own example.
let pending=null;
const topics={
  simulation:"Simulation",logic:"Logic",queue:"Queues",memory:"Memory",
  timing:"Clocks",signal:"Signals",program:"Programs",counter:"Counters"
};
function category(group,demo){
  if(group==="Simulation")return "simulation";
  if(demo==="queue"||/queue|generated heads|cyclic tag|generated letters|generated inputs/i.test(group))return "queue";
  if(/counter|counting|subtraction/i.test(group))return "counter";
  if(/clock|oscillator|timing|countdown/i.test(group))return "timing";
  if(demo==="ping"||/signal|packet|alarm|halt|moving target|routing|detection/i.test(group))return "signal";
  if(/program|scanner|decision/i.test(group))return "program";
  if(/logic|gate|comparison|nor circuits/i.test(group)&&demo!=="wake")return "logic";
  return "memory";
}
