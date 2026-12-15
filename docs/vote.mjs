// Read the real output first. The logical model and three predictions
// below are independent checks. They never supply cells to the simulation.
import {controllers} from "./vote-data.mjs";
import {row} from "./engine.mjs";
import {unpack} from "./holly.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const {period,rows,packets}=controllers;
const read=66977,write=66987,long="XHHX01XHH";
const verbs={H:"Hold",X:"Invert",0:"Clear",1:"Set"};
const advance=(x,op)=>op==="H"?x:op==="X"?1-x:Number(op);
const apply=(x,code)=>[...code].reduce(advance,x);
const replace=(s,j,c)=>s.slice(0,j)+c+s.slice(j+1);
const decoded=new Map();

// Rows are stored as a new western prefix plus a shared eastern suffix
// of the preceding controller. Decode just the pieces used by this seed.
function program(code){
  let need=code.length*period,out="";
  for(let i=rows.findIndex(([list])=>list.includes(code));need>0&&i>=0;i--){
    const [[first],length,bytes]=rows[i],share=period*first.length-length;
    if(need<=share)continue;
    if(!decoded.has(i))decoded.set(i,unpack(bytes,length));
    out+=decoded.get(i).slice(length-(need-share));
    need=share;
  }
  check(need===0&&out.length===period*code.length);
  return out;
}

export function voteSeed(word){
  const m=/^([01])\/([HX01]+)(?:\/([01]+))?$/.exec(word);
  if(!m||(m[2].length!==3&&m[2]!==long)||(m[3]&&m[3].length!==m[2].length))
    throw Error("Use an input bit, three operations and three error switches. Try 1/XHH/100.");
  const bit=Number(m[1]),code=m[2],fault=m[3]??"0".repeat(code.length);
  const initial=row(program(code)+packets[bit*7],-period*code.length);
  const changes=new Map();
  for(let i=0;i<fault.length;i++)if(+fault[i])changes.set(i*period+write,1184);
  return {initial,changes,bit,code,fault};
}

export function voteRun(p){
  const {initial,changes,bit,code,fault}=voteSeed(p.word);
  const sim=packedOrbit(initial,period*code.length,-128,1376,changes);
  const events=[],turns=[],timeline="HH"+code;
  const note=(...args)=>events.push(point(sim,...args));
  const at=t=>String(1-sim.cell(t,4))+sim.cell(t,6)+sim.cell(t,7);
  let ideal=bit,observed="",expected="",queue=String(bit).repeat(3);
  const protectedRun=!/1.?1/.test(fault);
  for(let k=0;k<code.length;k++){
    const t=k*period,slots=at(t),op=code[k],bad=!!Number(fault[k]);
    const predictions=[...slots].map((x,j)=>apply(+x,timeline.slice(k+j,k+3)));
    ideal=advance(ideal,op);
    const result=sim.cell(t+read,1188),pin=sim.cell(t+write,1184);
    check(slots===queue&&result===pin&&result===Number(predictions[0]+predictions[1]+predictions[2]>=2));
    if(protectedRun)check(result===ideal);
    const stored=pin^Number(bad);
    queue=slots.slice(1)+stored;
    expected+=ideal;observed+=result;
    turns.push({k,t,slots,predictions,op,bad,result,stored,ideal,queue});
    note(t,4,4,[0,2,3],String(k+1),verbs[op]+" · stored "+slots,
      "Read sites 4, 6 and 7. Invert site 4. The stored values refer to different dates. Advancing each to this instruction gives "+predictions.join(", ")+".","Raw sites");
    note(t+read,1188,1,[0],"Read","Rule 30 outputs "+result,result===ideal?
      "Site 1188 gives the correct result. The three predictions explain this bit, but no external vote is needed.":
      "Enough recent writes were damaged to defeat this code. The correct result would be "+ideal+".","Site 1188");
    note(t+write,1184,1,[0],"Write",bad?"Flip "+pin+" to "+stored+" after this sample":"Write "+pin,
      "The second copy arrives ten ticks later. "+(bad?"This diagnostic changes only site 1184 before taking the next step.":"This site continues unedited.")+
      " The two newer values move up and the new write joins them.","Site 1184");
  }
  check(at(sim.end)===queue);
  note(sim.end,4,4,[0,2,3],"End","Returned slots "+queue,
    observed===expected?"All "+code.length+" reads agree with the program. Try two adjacent faults during HHH.":
      "The code could not repair every damaged write. Compare the same program with a single fault.","Raw sites");
  return finish(sim,{...p,flip:false},events,{span:76,siteAxis:true,canFlip:false,
    comparison:read,vote:{bit,code,fault,turns,observed,expected,protectedRun}});
}

export function votePanel(s){
  const {bit,code,fault,turns,protectedRun}=s.vote;
  const select=(label,word,on,attrs="")=>`<button data-loop-input="${word}" data-loop-at="0" aria-pressed="${on}" ${attrs}>${label}</button>`;
  const key=(b=bit,c=code,f=fault)=>b+"/"+c+"/"+f;
  const flip=j=>key(bit,code,replace(fault,j,1-Number(fault[j])));
  const steps=turns.map(({op,k,t,bad})=>
    `<div class="vote-step" data-vote-step="${k}">
      <button data-pass="${t+read}" aria-label="Read instruction ${k+1}, ${verbs[op]}">${k+1} · ${verbs[op]}</button>
      <b data-vote-result="${k}">·</b>
      ${select(bad?"Flip":"Clean",flip(k),bad,`data-fault="${k}" aria-label="Flip write ${k+1}"`)}
    </div>`).join("");
  return `<div class="choice-chart loopback-chart vote-chart">
    <div class="row spread"><h3>Vote · a protected bit</h3><span>${fault.includes("1")?"Diagnostic copy":"Ordinary orbit"}</span></div>
    <div class="row"><span>Start</span>${[0,1].map(b=>select(b,key(b),b===bit)).join("")}
      ${select("Single fault","1/XHH/100",s.word==="1/XHH/100")}
      ${select("Two adjacent","1/HHH/110",s.word==="1/HHH/110")}
      ${select("Nine steps","1/"+long+"/100100100",code===long)}
      ${select("No faults",key(bit,code,"0".repeat(code.length)),!fault.includes("1"))}</div>
    <div class="vote-steps">${steps}</div>
    <small>Choose a step to read its result. Toggle the switch below it to corrupt the write ten ticks later.</small>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3 data-v-step></h3><b data-v-label></b></div>
        <div><span>Stored slots</span><b data-v-stored></b></div>
        <div><span>Predictions</span><b data-v-predict></b></div>
        <div><span>Write at 1184</span><b data-v-write></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Read at 1188</h3><b data-v-now></b></div>
        <div><span>Observed</span><b data-v-seen></b></div>
        <div><span>Expected</span><b data-v-ideal></b></div>
        <div><span>Result</span><b data-v-status></b></div>
      </div>
    </div>
    <div class="row"><span>Go to</span><button data-pass="0" data-v-jump>Read</button>
      <button data-pass="0" data-v-jump>Write</button><button data-pass="0" data-v-jump>Return</button>
      <button data-pass="${s.end}">Finish</button></div>
    <small>${protectedRun?"At most one damaged write in any three. All reads are protected.":"Two writes are too close for the guarantee. Compare observed and expected bits."}</small>
  </div>`;
}

export function displayVote(panel,s,t){
  const {turns,observed,expected}=s.vote;
  const r=turns.findLast(e=>e.t<=t);
  const done=turns.filter(e=>e.t+read<=t).length;
  const put=(key,text)=>panel.querySelector("[data-v-"+key+"]").textContent=text;
  const prefix=v=>v.slice(0,done);
  put("step","Step "+(r.k+1));put("label",verbs[r.op]);
  put("stored",t===s.end?r.queue:r.slots);
  put("predict",r.predictions.join(" "));
  put("now",t>=r.t+read?r.result:"—");
  put("write",t<r.t+write?"—":r.bad?r.result+" → "+r.stored:r.stored);
  put("seen",prefix(observed).padEnd(turns.length,"·"));
  put("ideal",prefix(expected).padEnd(turns.length,"·"));
  put("status",!done?"Waiting":prefix(observed)!==prefix(expected)?"Mismatch":"Match");
  panel.querySelectorAll("[data-vote-step]").forEach((el,i)=>{
    el.classList.toggle("current",i===r.k);
    const b=el.querySelector("b");
    b.textContent=i<done?observed[i]:"·";
    b.classList.toggle("miss",i<done&&observed[i]!==expected[i]);
  });
  panel.querySelectorAll("[data-v-jump]").forEach((b,i)=>b.dataset.pass=r.t+[read,write,period][i]);
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
