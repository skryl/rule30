// One stationary clock, two alternating head sites. The tape reader
// consults later contacts. Only site 3 is needed to recognize the alarm.
import {row} from "./engine.mjs";
import {controllers} from "./vote-data.mjs";
import {west,tail} from "./halt-chord-data.mjs";
import {little} from "./halt.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const supports=[0xb08a5b6dea5a8en,0x488318ce0a5a8en,0x19f08100fa5a8en,0x66fae3e26a5a8en];
const trials=["0000","1001","1111"];
const rhythm="10101111100",end=352;
const sites=[81,24,89,32];
function seed(word,plane){
  if(plane){
    let n=0x19c3380c4a5a8en;
    for(let i=0;i<4;i++)n|=BigInt(word[i])<<BigInt(sites[i]-1);
    return row(west+little(n,56),-4,tail);
  }
  const n=parseInt("1"+[...word].reverse().join(""),2);
  const bits=word.length===4?
    supports[2*Number(word[0])+Number(word[2])]|(BigInt(word[1])<<34n)|(BigInt(word[3])<<42n):
    0xa5a8en|(BigInt(controllers.cadence[n])<<20n)|(BigInt(n)<<50n);
  return row(west+little(bits,56),-4,tail);
}
function decode(pins,t,depth=9){
  const {clock,head,extra,step}=pins(t);
  if(pins(t+(clock?24:29)).clock)return "";
  if(!depth)return (clock?"1":"01")+(extra?"01":"");
  const rest=decode(pins,t+step,depth-1);
  return head+(clock&&head?rest.slice(0,-2):rest);
}

export function cadenceRun(p){
  const plane=p.mode==="plane";
  const edit=p.word.endsWith("/X"),word=p.word==="-"?"":edit?p.word.slice(0,-2):p.word;
  if(plane){
    if(!/^[01]{4}$/.test(word)||(edit&&word[1]+word[3]!=="00"))
      throw Error("Enter four input bits. A diagnostic /X requires both write bits to be zero.");
  }else if(!/^[01]{0,5}$/.test(word)||(edit&&!trials.includes(word)))
    throw Error("Enter up to five bits or − for empty. Try 0000/X to flip the first write decision.");
  const sim=packedOrbit(seed(word,plane),end+260,-130,216,edit?new Map([[30,30]]):null,3);
  const clock=sim.trace.join(""),events=[],turns=[];
  const pins=t=>{
    const c=Number(clock[t]),x=c?30:31;
    const raw=sim.cell(t,x)^Number(edit&&t===30);
    const head=plane&&!c?raw&sim.cell(t,84):raw;
    const extra=plane?1-sim.cell(t+(c?1:2),30):sim.cell(t,27);
    return {clock:c,site:x,head,extra,step:c?17:27};
  };
  const note=(...args)=>events.push(point(sim,...args));
  if(plane)note(0,24,66,[57,0,65,8],"Load","Four literal input sites",
    "The same support works for all 16 tapes. Only sites 81, 24, 89 and 32 supply A, B, C and D.","A B C D");
  else if(word.length===4)note(0,35,9,[0,8],"Start","Two independent write selectors",
    "Only sites 35 and 43 select writes. The support depends on the first and third bits, which are both discarded.","B and D");
  else note(0,51,word.length+1,Array.from({length:word.length+1},(_,k)=>k),"Start","Literal input and end bit",
    "The last 1 marks the end. A fitted support region on sites 21–50 also depends on this tape. The receiver reads the head before the literal input can reach it.","Input");
  let expected=word,empty=null,t=3;
  for(let j=0;j<16;j++){
    const {clock:c,head,site,step,extra}=pins(t);
    if(edit&&t===30)expected=String(head)+expected.slice(1);
    const queue=edit&&!j?word:decode(pins,t,plane?6:9);
    check(t===22*j+(j%2?8:3)&&queue===expected&&c===j%2);
    const write=!!(c&&head&&queue);
    turns.push({t,j,queue,c,head,site,step,write,extra});
    if(!queue){
      note(t,3,1,[0],"Empty","The queue is empty",
        "This is the first empty contact. The alarm will appear 32 ticks after the start of this frame.","Clock");
      empty=22*j;break;
    }
    check(head===+queue[0]);
    const action=write?"Append 01":"Remove "+head;
    const info=(edit&&t===30?"Flip site 30 just after the sample. ":"")+
      "The clock at site 3 is "+c+". Read "+(plane&&!c?"31 AND 84":site)+(write?" and append 01. ":" and skip the write. ")+
      "The next contact is "+step+" ticks away.";
    note(t,site,plane&&!c?54:1,plane&&!c?[0,53]:[0],"#"+(j+1),action+" · queue "+queue,info,"Site "+site);
    expected=queue.slice(1)+(write?"01":"");
    t+=step;
  }
  const first=clock.indexOf("11101"),report=first===-1?null:first+4;
  const lost=sim.trace.findIndex((v,k)=>v!==Number(rhythm[k%11]));
  check(report===(empty===null?null:empty+32)&&first===clock.lastIndexOf("11101")&&lost===(report??-1));
  if(report!==null)note(report,3,1,[0],"Alarm","One extra high completes 11101",
    "This is the only occurrence of the five-tick word. The detector uses no head information.","Site 3");
  note(end,3,1,[0],"End",report===null?"The clock continues forever":"The alarm ended at tick "+report,
    "Lean verifies the entire future. The simulator shows 352 ticks and uses extra rows to decode the tape.","Site 3");
  return finish(sim,{...p,flip:false},events,{span:80,siteAxis:true,canFlip:false,
    comparison:report??91,cadence:{word,plane,clock,edit,turns,empty,report}});
}

export function cadencePanel(s){
  const {word,edit,report,plane}=s.cadence;
  const select=(w,label=w)=>`<button data-loop-input="${w}" data-loop-at="0" aria-pressed="${s.word===w}">${label}</button>`;
  const choice=word.length===4?word:"0000";
  const positions=Array.from(["00","01","10","11"],([b,d])=>select(choice[0]+b+choice[2]+d,b+" · "+d));
  return `<div class="choice-chart loopback-chart cadence-chart">
    <div class="row spread"><h3>${plane?"Four input sites":"Cadence · head at 31 or 30"}</h3><span>${edit?"Diagnostic copy":"Ordinary orbit"}</span></div>
    ${plane?`<div class="row"><span>Flip</span>${sites.map((x,i)=>select(word.slice(0,i)+(1-word[i])+word.slice(i+1),"ABCD"[i]+" · "+x)).join("")}</div>`:""}
    <div class="row"><span>Write bits B · D</span>${positions.join("")}</div>
    <div class="row"><span>Compare</span>${select("0000","Halt")}${select("0000/X","Flip at 30")}${plane?select("1111","All high"):select("01010","Five bits")+select("-","Empty")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Queue</h3><b data-cad-queue></b></div>
        <div><span>Contact</span><b data-cad-read></b></div>
        <div><span>Head</span><b data-cad-head></b></div>
        <div><span>Action</span><b data-cad-action></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Clock · site 3</h3><b data-cad-wave></b></div>
        <div><span>Head select</span><b data-cad-select></b></div>
        <div><span>Next contact</span><b data-cad-next></b></div>
        <div><span>Alarm · 11101</span><b data-cad-alarm></b></div>
      </div>
    </div>
    <div class="row"><span>Jump to</span>${[[3,"First read"],[30,"B"],[74,"D"],[91,"Return"],[report??206,report?"Alarm":"Repeat"]]
      .map(([t,id])=>`<button data-pass="${t}">${id}</button>`).join("")}</div>
    <small>The queue display checks up to ${plane?"six":"nine"} later contacts. The alarm just reads the last five bits at site 3.</small>
  </div>`;
}

export function displayCadence(panel,s,t){
  const {word,clock,report,turns,edit,plane}=s.cadence;
  const r=turns.findLast(a=>a.t<=t);
  const put=(k,v)=>panel.querySelector("[data-cad-"+k+"]").textContent=v;
  put("queue",(r?r.queue:word)||"ε");
  put("read",r?"Tick "+r.t:"Waiting");
  const selector=plane&&r&&!r.c?"31 ∧ 84":r?.site;
  put("head",r?.queue?"Site "+selector+" · "+(edit&&r.t===30?(1-r.head)+" → ":"")+r.head:"—");
  put("action",!r?"Ready":!r.queue?"Stop":r.write?"Write 01":"Pop");
  put("wave",clock.slice(Math.max(0,t-10),t+1).padStart(11,"·"));
  put("select",!r?.queue?"—":r.c+" → "+selector);
  put("next",!r?"Tick 3":r.queue?"Tick "+(r.t+r.step):"—");
  put("alarm",report!==null&&t>=report?"Tick "+report:"Quiet");
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
