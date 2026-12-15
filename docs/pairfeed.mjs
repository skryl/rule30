// The displayed tape comes from a fresh local decode of one physical row.
// A separate source calculation checks it and supplies no state to the orbit.
import {row} from "./engine.mjs";
import {west,tail} from "./halt-chord-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

function decode(raw){
  const x=[0,...raw.split("").map(Number)];
  const n=!x[26]&&x[27]!==x[39]?1:(!x[21]||x[31]===x[33])?
    x[37]&&!x[42]?3:x[29]?4:2:x[32]?5:0;
  const head=x[38]^((1-x[35])&x[41]&(1-x[51]));
  const queue=[head,
    (1-x[25])&(x[26]^((1-x[50])|(x[32]^(x[30]|x[36])))),
    x[22]^x[43]^(x[47]|(x[34]^x[51])),
    x[25]^(x[30]|(x[46]&x[48])),x[34]].slice(0,n).join("");
  return {queue,write:!!(n&&head&&x[21]===x[35])};
}

export function pairfeedRun(p){
  if(!/^[01]{2}$/.test(p.word))throw Error("Enter two switches, for example 10.");
  const [a,b]=[...p.word].map(Number);
  const start=0x949be54cc61a5a8en^(BigInt(1-a)<<35n)^(BigInt(1-b)<<47n);
  const seed=row(west+little(start,64),-4,tail);
  const sim=packedOrbit(seed,320,-126,170,null,3);
  const events=[],turns=[],arrivals=[];
  const clock=sim.trace.join(""),report=clock.indexOf("11101")+4;
  const note=(t,x,w,taps,id,label,info,role)=>events.push(point(sim,t,x,w,taps,id,label,info,role));
  let expected="0"+a+"0"+b+"0";
  const input=expected;
  for(let j=0;j<=9;j++){
    const t=22*j,{queue,write}=decode(sim.read(t,1,51));
    check(queue===expected);
    check(write===!!(queue&&j%2&&queue[0]==="1"));
    turns.push({t,queue,write});
    const title=queue?"Queue "+queue:"The tape is empty";
    if(!j)note(0,36,13,[0,12],"Input","Start with "+queue,
      "Only sites 36 and 48 vary. The machine deletes the first 0 and moves to the rule 01.","Two switches");
    else if(!queue)note(t,21,7,[0,1,2,3,4,5,6],"Empty",title,
      "The first empty row starts a 32-tick delay. The detector keeps looking for 11101 at site 3.","Stop operand");
    else if(j===1||j===3)note(t,38,1,[0],write?"Write":"Skip",title,
      "Site 38 reads "+queue[0]+". "+(write?"The enabled write appends 01 after the waiting symbols.":"Nothing is appended."),"Write input");
    else if(j===2||j===4){
      const delivered=turns[j-1].write;
      if(delivered){
        check(sim.read(t,30,1)+sim.read(t,34,1)==="01");arrivals.push(t);
      }
      if(j===4)note(t,34,3,[2,0],"Both",title,
        "Read sites 36 and 34 in that order. They still distinguish the two write decisions, even if only one succeeded.","Write flags");
      else note(t,30,5,[0,4],"Slot",title,delivered?
        "The first generated pair is visible at 30 and 34. It waits behind three original symbols.":
        "The first write was skipped. Three original symbols are still waiting.","30 and 34");
    }
    else note(t,35,17,[3,0,6,16],"Read",title,
      "The original input is gone. The head now reads generated bit "+queue[0]+". No further pair is written.","Head taps");
    if(!queue)break;
    expected=queue.slice(1)+(write?"01":"");
  }
  const empty=turns.at(-1).t;
  const pair=(t,x,y)=>String(sim.cell(t,x))+sim.cell(t,y);
  check(pair(0,36,48)===p.word&&pair(88,36,34)===p.word);
  check(pair(44,36,48)===(a+b).toString(2).padStart(2,"0")&&pair(88,21,46)===pair(44,36,48));
  check(empty===110+44*(a+b)&&report===empty+32&&clock.lastIndexOf("11101")===report-4);
  note(report,3,1,[0],"Alarm","The last high completes 11101",
    "A fixed five-tick word reports each of these four inputs exactly once. The two one-write runs finish together.","Site 3");
  note(320,3,1,[0],"End","Report at "+report,
    "These four unedited orbits use up to five queue positions. A compiler for arbitrary inputs is still open.","Site 3");
  return finish(sim,{...p,flip:false},events,{span:78,siteAxis:true,canFlip:false,comparison:88,
    pairfeed:{turns,clock,arrivals,report,empty,input}});
}

export function pairfeedPanel(s){
  const {input,turns,report}=s.pairfeed;
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Pair Feed · two independent writes</h3><span data-pf-run></span></div>
    <div class="row"><span>Input</span>${["00","10","01","11"].map(v=>`<button data-loop-input="${v}" data-loop-at="0" aria-pressed="${v===s.word}">0${v[0]}0${v[1]}0</button>`).join("")}</div>
    <div class="reel-pair"><div class="reel-record">
      <div><h3>At the head</h3><b data-pf-read></b></div>
      <div><span>Queue</span><b data-pf-queue></b></div>
      <div><span>Action</span><b data-pf-action></b></div>
      <div><span>Delivered at</span><b data-pf-pairs></b></div>
    </div><div class="reel-record">
      <div><h3>Raw sites</h3><b>${input}</b></div>
      <div><span>36, 34 at 88</span><b data-pf-saved></b></div>
      <div><span>Sum at 88</span><b data-pf-sum></b></div>
      <div><span>Site 3 · 11101</span><b data-pf-alarm></b></div>
    </div></div>
    <div class="row"><span>Queue</span>${turns.map(r=>`<button data-pass="${r.t}">${r.queue||"ε"}</button>`).join("")}<button data-pass="${report}">Alarm</button></div>
    <small>Each step takes 22 ticks. A leading one can append 01 on every other step. Choose 01010 to see two such pairs waiting together.</small>
  </div>`;
}

export function displayPairfeed(panel,s,t){
  const {turns,arrivals,report}=s.pairfeed;
  const put=(k,v)=>panel.querySelector("[data-pf-"+k+"]").textContent=v;
  const k=turns.findLastIndex(r=>r.t<=t),r=turns[k];
  put("run","Step "+(k+1));put("read","Tick "+r.t);
  put("queue",r.queue||"ε");put("action",!r.queue?"Stop":r.write?"Append 01":"Pop");
  put("pairs",arrivals.filter(v=>v<=t).join(", ")||"—");
  const at=(x,y)=>t<88?"—":String(s.cell(88,x))+s.cell(88,y);
  put("saved",at(36,34));put("sum",at(21,46));put("alarm",t<report?"Quiet":"Tick "+report);
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===(t>=report?report:r.t)));
}
