// Two fixed programs with literal input pins on the same period-13 wall.
// Derive the stationary alarm before computing the external source guide.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,changes,lesson,little,taps} from "./halt.mjs";
import {portColumn,trials,west} from "./halt-port.mjs";

const toggles={
  qduo:{
    "0":[[6,32,"Empty"],[66,93,"Other head"],[114,133,"Other end"]],
    "1":[[66,93,"New zero"],[114,133,"Empty"],[706,5,"Site 5"],[706,6,"Site 6"],[6,32,"Early bit"]],
  },
  qneedle:{
    "01":[[6,48,"Mark"]],"11":[[82,124,"Mark"]],"1":[[42,84,"Miss"]],
    "10":[[118,155,"New one"],[0,44,"Writer"],[82,124,"Miss"],[94,135,"New zero"],
          [82,119,"Stored one"],[94,131,"Waiting one"]],
  }
};
export const tapes={qduo:["0","1","01","11"],qneedle:["-","0","1","00","01","10","11"]};

function install({mode,word}){
  const [w,id,...extra]=word.split("/"),binary=mode==="qneedle";
  const opts=toggles[mode][w]??[];
  if(!tapes[mode].includes(w))throw Error(binary?"Enter − or a tape of up to two bits.":"Choose 0, 1, 01 or 11.");
  if(extra.length||(id!==undefined&&(!/^[0-9]$/.test(id)||!opts[+id])))
    throw Error("No such edit. Choose one of the single-cell controls below.");
  const tape=w==="-"?"":w,which=+(id??0),edit=opts[which]?.slice(0,2);
  const a=BigInt(+(tape[0]??0)),b=BigInt(binary?+(tape[1]??!tape):tape.length-1);
  const x=binary?0x56064efbafa9cn^(a<<43n)^(b<<41n)^(BigInt(tape.length<2)<<39n):
    0x5ca52e7e9cn^(a<<33n)^(b<<26n);
  return {seed:row(little(x,binary?51:39),1,west),x,tape,edit,binary,w,which,opts};
}

// The queue tap of rank r is where the right-moving frame first
// differs after 2 * 2^r ticks, scanning from the eastern end.
function tap(x,r){
  let y=x;
  for(let t=0;t<2*2**r;t++)y^=(y>>1n)|(y>>2n);
  check(y!==x);
  return (x^y).toString(2).length;
}
function binaryAge(w){
  return 2*[...w].reduceRight((q,b)=>2*q+1+Number(b),0)+5;
}

// Execute the table read off this orbit for the guided captions. On a
// changed copy only label the source through the edit itself.
function visits(sim,{binary,x,tape},cut){
  const bits=binary?sim.read(0,50,2):sim.read(1,38,3);
  check(bits===(binary?"01":"011"));
  const table=binary?[bits,""]:[bits.slice(0,1),bits.slice(1)];
  const stamp=binary?(k,w)=>2*2**k*binaryAge(w):(k,w)=>2*8**k*age(w);
  const start=stamp(0,tape),log=[];
  let w=tape;
  for(let k=0;k<=4;k++){
    const t=stamp(k,w)-start;
    if(t>sim.end||cut&&t>cut[0])break;
    const slot=k%2,write=w[0]==="1"?table[slot]:"";
    const mark=binary&&slot===1&&w[0]==="1";
    const next=w.slice(1)+write;
    const site=!w&&binary?null:t+tap(x,binary?k+1:3*k+(w?1:2));
    const raw=site===null?null:sim.cell(t,site);
    if(!binary)check(raw===(w?+w[0]:1));
    log.push({t,w,k,slot,mark,write,next,site,raw,generated:k>=tape.length&&!!w});
    if(mark||!w||(!binary&&k===1&&w[0]==="1"))break;
    w=next;
  }
  return {table,log};
}

export function directClock(p){
  const input=install(p),{seed,binary,w,which,edit,opts}=input;
  const cut=p.flip&&edit;
  const end=binary?1144:800;
  const sim=packedOrbit(seed,end,-540,1650,changes(p,edit));
  const column=portColumn(sim),{first}=column;
  const reads=trials(sim,cut),last=reads.at(-1);
  check(first===(last.stay?null:last.t+8));
  const {table,log}=visits(sim,input,cut);
  if(!cut)check((first!==null)===(binary?log.some(e=>e.mark):log.some(e=>!e.w)));
  const normal=binary?({"01":311,"10":1065,"11":493}[w]??null):({"0":207,"1":714}[w]??null);
  const expected=!cut?normal:binary?(w==="1"?649:null):w==="0"&&which?207:null;
  check(first===expected);
  const target=normal??(binary?649:714),events=new Map();
  function put(t,x,n,id,title,info,role){
    events.set(t,point(sim,t,x,n,taps(n),id,title,info,role));
  }
  for(const v of log){
    const {t,site,w,mark,slot,raw,write,next,generated}=v;
    if(!w){
      if(site!==null)put(t,site,1,"Empty","No bit remains",
        "The empty delimiter is high at site "+site+". The queue is now empty. The stationary clock has not yet responded.","End tap");
      else put(t,0,1,t?"Empty":"In","The tape is empty",
        "The target is a one read in slot 1. Running out of symbols leaves the oscillator in phase.","Site 0");
      continue;
    }
    const title="Slot "+slot+" · "+(generated?"generated ":"")+"head "+w[0];
    const data="Site "+site+" stores "+(raw===+w[0]?"the head":"its complement")+". ";
    const move=mark?"A one in slot 1 is the target.":
      "Remove "+w[0]+(write?" and append "+write:"")+". "+(next?"Queue becomes "+next+".":"The queue will be empty.");
    put(t,site,1,t===0?"In":mark?"Mark":generated?"New":write?"Write":"Pop",title,
      "Queue "+w+". "+data+move,mark?"Marked head":"Head tap");
  }
  if(!binary)put(1,38,3,"Rules","Read both appendants",
    "The first bit 0 belongs to slot 0. The last two bits 11 belong to slot 1. Append only when the head is one.","Table");
  if(edit&&!events.has(edit[0])){
    const [t,x]=edit;
    const candidate=!binary&&(t===6||t===66||t===114);
    put(t,x,1,"Bit",opts[which][2]+" · site "+x,
      candidate?"This is a contact on a different input. The same physical value can occur outside the intended command.":
      t===706?"Site "+x+" is part of the five-cell gate. A one here restores the thirteen-tick rhythm.":
      "This bit is still waiting behind a zero. Follow its effect on the later mark.","Selected cell");
  }
  if(edit){
    const e=events.get(edit[0]);
    e.info+=cut?" In this diagnostic copy invert site "+edit[1]+" after sampling. Source labels stop here.":
      " Use Flip to change site "+edit[1]+" after this reading.";
  }
  if(first!==null){
    if(!events.has(last.t))put(last.t,4,5,"Send","Trial "+(last.t-17)/13+" sends a signal",
      "The live operand "+last.word+" prevents the usual return. Site 0 will miss a high eight ticks later.","Sites 4–8");
    put(first-1,0,2,"Near","Two zeros down site 0",
      "The live pair reads 01. The next zero will complete the alarm.","Sites 0–1");
    put(first,-3,4,"Low","First missing high at site 0",
      "The three readings 000 end here. The other two tests first succeed on this tick as well.","Sites −3 to 0");
  }else{
    put(target,-3,4,"High","The clock stays on time",
      "Site 0 still reads one at this phase. Lean proves every subsequent cycle stays intact.","Sites −3 to 0");
  }
  const productive=!cut&&(binary?w==="1":w.length===2);
  put(end,0,1,"End",first!==null?"First alarm recorded":productive?"Writing forever":"No alarm, ever",
    first!==null?"This experiment dates the first missing high. Later readings can change.":
    productive?"The program keeps generating bits. The oscillator keeps repeating forever.":
    "The replay stops here. The proof rules out a missing high at all later times.","Site 0");
  const direct={binary,w,which,opts,table,log,cut,productive};
  const signal={column,first,receiver:{reads,target,direct},compareAt:target};
  const view=lesson(sim,p,[...events.values()],edit,binary?"Mark a one in slot 1":"Stop on an empty tape",
    "The external guide locates the commands. The stationary detector only reads site 0, once per tick.",signal);
  view.siteAxis=true;
  const regions=view.regions;
  view.regions=t=>[[0,1,"pulse"],...regions(t)];
  return view;
}

export function directChart(s){
  const {target,direct}=s.signal.receiver;
  const {binary,w,opts,which,table}=direct;
  const symbols=word=>word==="-"?"ε":word;
  const comparison=s.signal.first??target;
  const choose=(v,label)=>`<button data-tape="${v}" aria-pressed="${v===w&&!s.flip}">${label}</button>`;
  const choices=tapes[s.mode].map(v=>choose(v,symbols(v))).join("");
  const edits=opts.map(([t,x,label],j)=>
    `<button data-direct-edit="${j}" aria-pressed="${j===which&&s.flip}" title="Flip site ${x} after tick ${t}">${label} · ${t}</button>`
  ).join("");
  return `<div class="choice-chart direct-chart">
    <div class="row spread"><h3>${binary?"Mark a 1 in slot 1":"Detect an empty queue"}</h3>
      <button data-pass="${comparison}">Compare · ${comparison}</button></div>
    <div class="row"><span>Input</span>${choices}</div>
    <div class="direct-guide">
      <div class="row spread"><span>External guide</span><span data-direct-at></span></div>
      <div class="row spread">
        <div class="direct-tape" data-direct-tape></div>
        <div class="row">${table.map((a,k)=>`<span data-slot="${k}">${k} → ${a||"ε"}</span>`).join("")}</div>
      </div>
      <p data-direct-step></p>
    </div>
    ${edits?`<div class="row"><span>Flip one cell</span>${edits}</div>`:""}
    <small>${s.flip?"Diagnostic copy · change site "+s.edit[1]+" after tick "+s.edit[0]+". Select an input to restore the ordinary run.":
    "Slot 0 starts. Remove one bit per step. Only a 1 appends the selected word. The live alarm below uses site 0 alone."}</small>
  </div>`;
}

export function displayDirect(panel,s,t){
  const {log,cut,productive}=s.signal.receiver.direct;
  const v=log.findLast(e=>e.t<=t),done=cut&&t>cut[0];
  const guide=panel.querySelector(".direct-guide");
  const tag=done?"edited":v.k;
  if(guide.dataset.turn===String(tag))return;
  guide.dataset.turn=tag;
  guide.querySelector("[data-direct-at]").textContent=done?"Stopped at "+cut[0]:"Turn "+v.k+" · tick "+v.t;
  guide.querySelector("[data-direct-tape]").innerHTML=done?"—":v.w?
    [...v.w].map(b=>`<b>${b}</b>`).join(""):"ε";
  for(const cell of guide.querySelectorAll("[data-slot]"))
    cell.classList.toggle("selected",!done&&!!v.w&&Number(cell.dataset.slot)===v.slot);
  const data=v.site!==null?"Site "+v.site+" reads "+v.raw+". ":"";
  const step=v.mark?"Marked 1.":!v.w?"The tape is empty.":
    "Remove "+v.w[0]+(v.write?", append "+v.write:"")+". Next tape "+(v.next||"ε")+".";
  guide.querySelector("[data-direct-step]").textContent=done?
    "The edit changed the orbit. Only the fixed detector continues.":
    data+step+(productive&&v===log.at(-1)?" Later writes continue forever.":"");
}
