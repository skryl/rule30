// A controller is a column of incoming pulses. Solve the left
// program once. Execution below reads only physical Rule 30 cells.
import {row,GATES} from "./engine.mjs";
import {stopWall,final} from "./controller-data.mjs";
import {detector} from "./commands.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const words=[0x480073757,0x2b3397c353f,0xfc80073757,0x39b397c353f];
const actions={T:"1230",S:"3102",M:"1013",X:"1023",F:"2302",I:"0123"};
const rev=s=>[...s].reverse().join("");
const little=x=>rev(x.toString(2));
const next=(f,g)=>Array.from(f,x=>g[x]).join("");
const labels=["No match","Ends in 1","Ends in 10","Found 101"];
const pair=i=>String(i&1)+(i>>1);
const hexpair=w=>Array.from({length:4},(_,i)=>
  (parseInt(w[0],16)>>i&1)+2*(parseInt(w[1],16)>>i&1)).join("");

function clocked(){
  let words=new Map([["0123",""]]);
  for(let i=0;i<8;i++){
    const m=new Map();
    for(const [f,p] of words)for(const key of "SXF"){
      const g=next(f,actions[key]);
      if(!m.has(g))m.set(g,p+key);
    }
    words=m;
  }
  check(words.size===256);
  return words;
}
function shortest(){
  const m=new Map([["0123",""]]);
  for(const [f,p] of m)for(const key of "TSM"){
    const g=next(f,actions[key]);
    if(!m.has(g))m.set(g,p+key);
  }
  check(m.size===256);
  return m;
}
export const keys=clocked();
const compact=shortest();
const crossing=(n,tail="")=>["011111001000".repeat(n),"011".repeat(10*n)+tail];
const step={
  I:[crossing(5)],T:[crossing(1)],
  S:[crossing(4,little(772269325926367)),crossing(7)],
  X:[crossing(4,little(976228571394015)),crossing(7)],
  F:[crossing(4,little(1076414902552953)),crossing(7)],
  M:[["",little(8690863988089).padEnd(44,"0")],crossing(6)]
};
const segments=script=>Array.from(script,c=>step[c]).flat();
const size=script=>segments(script).reduce(([x,t],[a,b])=>[x+a.length,t+b.length],[0,0]);
const number=s=>s?BigInt("0b"+rev(s)):0n;

function inverse(rail,pulses){
  const top=1n<<BigInt(pulses.length-1);
  let a=number(pulses),b=0n;
  for(let i=0;i<rail.length;i++){
    const entry=rail[i]?top:0n;
    rail[i]=Number(a&1n);
    [a,b]=[((a>>1n)|entry)^(a|b),a];
  }
}

function prepend(rail,head){
  if(!head)return;
  rail.copyWithin(head.length,0);
  for(let i=0;i<Math.min(head.length,rail.length);i++)rail[i]=+head[i];
}
function program(rail,script){
  for(const [head,pulses] of segments(script).reverse()){
    inverse(rail,pulses);
    prepend(rail,head);
  }
}
function loop(rail,script){return cyclicRail(rail,segments(script));}
export function cyclicRail(rail,parts){
  // Enforce equality of the final and initial controller simultaneously.
  const stages=parts.map(([head,pulses])=>({
    head:number(head),delay:BigInt(head.length-1),a:number(pulses),b:0n,
    top:BigInt(pulses.length-1),out:0n
  }));
  for(let j=0;j<rail.length;j++){
    for(const s of stages)s.out=(s.delay>=0n?s.head:s.a)&1n;
    rail[j]=Number(stages[0].out);
    stages.forEach((s,i)=>{
      const u=stages[(i+1)%stages.length].out;
      if(s.delay>=0n)s.head=(s.head>>1n)|((s.a&1n)<<s.delay);
      [s.a,s.b]=[((s.a>>1n)|(u<<s.top))^(s.a|s.b),s.a];
    });
  }
}
function guarded(rail,blocks){
  const commands=Array(10*blocks-1).fill(2).concat([3,0,0,4,3,5,3,3,3],final);
  const pulses=commands.map(c=>"0"+"1".repeat(c)).join("");
  for(let j=pulses.length;j>0;j-=2048)
    inverse(rail,pulses.slice(Math.max(0,j-2048),j));
  prepend(rail,crossing(blocks)[0]);
}
function source(s){
  const {start,width,time,cyclic,watch,raw,blocks,script}=s;
  const left=cyclic?time+width+600:time+600;
  const rail=Uint8Array.from({length:start+left+1},(_,i)=>+stopWall[i%155]);
  if(cyclic)loop(rail,script);
  if(watch)guarded(rail,blocks);
  program(rail,cyclic?"I":(watch?"":"I")+script);
  return row(rail.reverse().join("")+little(raw),-left);
}

function config(p){
  const dfa=p.mode==="dfa",cyclic=p.mode==="duetloop",watch=p.mode==="duetwatch";
  let ops=[],pattern="",symbols="",prefix=watch?"":"I";
  if(dfa){
    const m=/^(?:([0-3]{4})\/([0-3]{4})\/([0-9A-F])\/)?([01]{1,10})$/.exec(p.word);
    if(!m)throw Error("Use 1–10 bits, or give the 0 and 1 tables, acceptance mask and bits. Try 0203/1133/8/00101.");
    const [,zero="0203",one="1133",mask="8",w]=m;
    symbols=w;
    const test=Array.from({length:4},(_,j)=>parseInt(mask,16)>>j&1).join("");
    pattern=zero==="0203"&&one==="1133"&&mask==="8"?"101":"";
    ops=[...w].map(c=>({label:c,f:+c?one:zero})).concat({label:"?",f:test});
  }else{
    const limit=watch?1:cyclic?3:7,words=p.word.split("/");
    if(words.length>limit||words.some(w=>!/^[0-9A-F]{2}$/.test(w)))
      throw Error(`Use ${limit===1?"one pair":"up to "+limit+" pairs"} of hex opcodes${limit===1?"":" separated by /"}. Try ${watch||cyclic?"3A":"86/3A/76"}.`);
    ops=words.map(label=>({label,f:hexpair(label)}));
  }
  ops.forEach(op=>{
    op.text=(cyclic||watch?compact:keys).get(op.f)||"TTTT";
  });
  const script=ops.map(op=>op.text).join("");
  const [dx,dt]=size(script),runs=cyclic?Math.max(2,Math.min(6,Math.floor(13500/dt))):1;
  const [offset,t0]=size(prefix);
  const blocks=watch?2*Math.ceil(dt/3)+2:0;
  const start=cyclic?offset:offset+dx+12*blocks;
  const time=t0+dt*runs+(watch?30*blocks+90:0);
  const s=p.state;
  const raw=watch?words[s]:0x995+(s&1)*2+(s>>1)*2**24;
  return {dfa,cyclic,watch,ops,pattern,symbols,script,runs,t0,blocks,start,time,width:runs*dx,raw};
}

export function duet(p){
  const cfg=config(p);
  const {dfa,cyclic,watch,ops,pattern,script,runs,t0,start,time,width}=cfg;
  const canFlip=!dfa&&(!(cyclic||watch)||p.state===2&&script.startsWith("T"));
  if(p.flip&&!canFlip)throw Error("For the feedback diagnostic, use pair 3A and state 2.");
  const edit=cyclic?[150,36]:watch?[0,start+36]:[0,start+2];
  const seed=source(cfg),sim=packedOrbit(seed,time,cyclic?-width-540:-540,start+540,p.flip?new Map([edit]):undefined);
  const events=[],steps=[];
  const sample=(...args)=>{
    const e=point(sim,...args);
    events.push(e);
    return e;
  };
  let base=start-(watch?0:60),tick=t0,i=p.state;
  if(!watch){
    const inp=sample(0,start+2,24,[0,23],"In","Two input cells",
      `The cells at ${start+2} and ${start+25} give the starting state ${i}. ${p.flip&&!cyclic?"The comparison copy flips the low bit immediately after this sample.":"The left part of the initial row contains the program."}`,"q · r");
    check(inp.value===pair(i));
    if(p.flip&&!cyclic)i^=1;
  }

  function read(id,title,info,role){
    const q=sim.cell(tick,base+4),r=sim.cell(tick,base+36);
    const state=q+2*r;
    const e=sample(tick,base+1,42,[3,35],id,title,
      `Sites ${base+4} and ${base+36} hold q = ${q} and r = ${r}. ${info}`,role);
    check(i===state&&parseInt(rev(e.raw),2)===words[state]);
    e.value=String(state);
    return {state,t:tick,x:base+4,q,r};
  }
  steps.push({...read(watch?"In":"Init","Load state "+i,
    `State = q + 2r. ${p.flip&&(watch||cyclic)?"After this read the comparison flips r alone.":"These two bits feed the next instruction together."}`,"State"),label:"Start"});
  for(let round=0;round<runs;round++){
    for(const op of ops){
      const prev=p.flip&&(cyclic||watch)&&steps.length===1?0:i;
      const [dx,dt]=size(op.text);
      base-=dx;tick+=dt;
      i=Number(op.f[prev]);
      const endTest=dfa&&op.label==="?";
      const gate=dfa?[]:Array.from(op.label,c=>GATES[parseInt(c,16)].name.replace(/\bA\b/g,"q").replace(/\bB\b/g,"r"));
      const title=endTest?(i?"Accept the word":"Reject the word"):dfa?
        `Read ${op.label} · ${pattern?labels[i]:"State "+i}`:
        `${gate[0]} and ${gate[1]}`;
      const info=endTest?`The acceptance table ${op.f} sends state ${prev} to ${i}. Site 4 holds the decision.`:
        dfa?`Table ${op.f} sends ${prev} to ${i}. ${pattern&&i===3?"The match is now permanent.":"The next symbol acts on this state."}`:
        `${gate[0]} writes q and ${gate[1]} writes r, using the same pair. ${cyclic?"The program repeats indefinitely.":"The resulting state is "+i+"."}`;
      const cells=read(endTest?"?":steps.length,title,info,endTest?"Decision":"State");
      steps.push({...op,...cells,prev,gate,round});
    }
  }
  let first=null,locked=null;
  if(watch){
    const t=time-60;
    ({first,locked}=detector(sim,time));
    const q=sample(t,2,1,[0],"Q","Return to the station",
      "The low bit is back at site 2. A one will make sites 0 and 1 show 01 on the next tick.","Low bit");
    check(+q.value===(i&1)&&(first===null?!(i&1):first===t+1));
    if(first!==null)sample(first,0,2,[0,1],"Hit","First report",
      "The detector sees 01 for the first time. It checked the same pair at every earlier tick.","Detector");
    else sample(locked,1,13,[0],"End","Permanently silent",
      "The detector is in a verified set of silent states. No future cells to its right can make it fire.","Site 1");
  }
  return finish(sim,p,events,{span:126,canFlip,edit,comparison:watch?(first??locked):cyclic?steps[Math.min(4,steps.length-1)].t:steps[1].t,first,locked,
    duet:{...cfg,steps}});
}

export function duetPanel(s){
  const {dfa,pattern,cyclic,watch,steps}=s.duet;
  const title=dfa?pattern&&s.state===0?"Find 101":"Read a word":cyclic?"Repeat the program":watch?"Watch sites 0 and 1":"Update both registers";
  return `<div class="row spread"><h3>${title}<b class="duet-verdict"></b></h3>
    <span class="scan-status">${dfa||!cyclic&&!watch?"3,040 ticks per action":cyclic?"Repeat indefinitely":"Stationary detector"}</span></div>
    <div class="duet-line">${steps.map((v,j)=>`<button data-pass="${v.t}" title="Read both registers at tick ${v.t}">
    <span>${v.label==="?"?"Test":v.label}</span><b>·</b><small>q · r ·</small></button>`).join("")}</div>
    <div class="duet-status"><div class="duet-rule"></div><div class="duet-table"></div></div>
    <small>${dfa?"Choose a symbol above. Its table sends each old state to a new one. The last step tests acceptance.":
    watch?"The low bit q travels to site 2. A one triggers a report on the next tick.":
    "Each step reads q and r together. The first opcode writes q and the second writes r."} State = q + 2r.</small>`;
}

export function updateDuet(panel,s,t){
  const {steps,dfa,watch,cyclic,pattern}=s.duet;
  const j=steps.findLastIndex(v=>v.t<=t),i=Math.max(1,j);
  const verdict=panel.querySelector(".duet-verdict");
  const hit=s.first!==null&&t>=s.first;
  verdict.textContent=watch?(hit?"Report · "+s.first:t>=s.locked&&s.locked!==null?"Silent":"Watching…"):
    j<0?"Loading":dfa&&j===steps.length-1?(steps[j].state?"Accepted":"Rejected"):
      "State "+steps[j].state;
  if(panel.dataset.duet===String(j))return;
  panel.dataset.duet=String(j);
  panel.querySelectorAll(".duet-line button").forEach((b,n)=>{
    const u=steps[n],seen=n<=j;
    b.classList.toggle("read",seen);
    b.setAttribute("aria-pressed",String(n===j));
    b.querySelector("b").textContent=seen?u.state:"·";
    b.querySelector("small").textContent=seen?`q ${u.q} r ${u.r}`:"q · r ·";
  });
  const v=steps[i],last=v.label==="?",from=j>=i-1?v.prev:null;
  const rule=panel.querySelector(".duet-rule");
  rule.innerHTML=`<strong>${dfa?last?"Acceptance test":`Read ${v.label}`:`q ← ${v.gate[0]} · r ← ${v.gate[1]}`}</strong>
    <span>${dfa&&pattern&&!last&&j>=i?labels[v.state]:!dfa&&cyclic?"Pass "+(v.round+1):"Table "+v.f}</span>`;
  panel.querySelector(".duet-table").innerHTML=Array.from(v.f,(x,k)=>
    `<span class="${k===from?"chosen":""}">${k} → ${x}</span>`).join("");
}
