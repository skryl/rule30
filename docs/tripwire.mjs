// A moving computation selects the writer of a different, stationary queue.
import {row} from "./engine.mjs";
import {west,tail} from "./halt-chord-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const pins=[224,220,219],key="100",idle="10101111100";
function tape(bit){
  if(!bit(10)||!bit(14))return "";
  if(bit(19))return bit(21)?"10":"11";
  return bit(16)?"0":"1";
}
export function tripwireRun(p){
  const exchange=p.mode==="exchange";
  const m=/^([01]{3})(?:\/([01]))?$/.exec(p.word);
  if(!m)throw Error(exchange?"Enter three bits. Add /1 to force 0101 or /0 for 0010 after tick 770.":"Enter three delivered bits. Add /0 or /1 to set site 63 on tick 704 in a diagnostic copy.");
  const word=m[1],control=m[2]===undefined?null:Number(m[2]),flag=Number(exchange?word.endsWith("00"):word===key);
  const changes=new Map();
  if(word!==key)changes.set(154,pins.filter((x,i)=>word[i]!==key[i]));
  if(control!==null&&control!==flag)changes.set(exchange?770:704,exchange?[29,30,31]:63);
  const seed=row(west+little(exchange?0x30832567de20a432328en:0x308378285e20a432328en,80),-4,tail);
  const sim=packedOrbit(seed,1188,-540,780,changes,3);
  const clock=sim.trace.join(""),turns=[],events=[];
  let expected="1",empty=null,rewrite=null;
  for(let t=0;t<=1188&&empty===null;t+=11){
    const bit=x=>sim.cell(t,x),q=tape(bit);
    check(q===expected);
    const write=q!=="1"?"":bit(24)||bit(25)?"0":bit(21)?"11":"10";
    turns.push({t,q,write});
    if(!q)empty=t;
    if(write==="10")rewrite=t;
    expected=q==="1"?write:q.slice(1);
  }
  const report=clock.indexOf("11101")+4;
  check(rewrite===((control??flag)?(exchange?792:924):(exchange?836:1012))&&empty===rewrite+33&&report===empty+21);
  check(report===sim.trace.findIndex((b,t)=>b!==+idle[t%11])&&clock.lastIndexOf("11101")===report-4);
  check(sim.cell(4,77)===1&&sim.cell(22,93)===1&&pins.map(x=>sim.cell(154,x)).join("")===key);
  if(!exchange)check(sim.cell(704,63)===flag);
  const add=(t,x,n,taps,id,title,info,role)=>events.push(point(sim,t,x,n,taps,id,title,info,role));
  add(0,10,16,[0,4,6,9,11],"Start","A single waiting one","The stationary queue starts repeating 1 → 11 → 1. Its head is read every eleven ticks.","Tape code");
  add(4,77,1,[0],"Input","A second queue reads one","The moving computation uses the cyclic rules 1 and 100.","Site 77");
  add(22,93,1,[0],"Head","The generated one returns","The moving head now sees its first output. That one selects a write of 100.","Site 93");
  add(154,219,6,[5,1,0],"Send","Generated word 100",
    word===key?"All three sites come from the moving computation.":"This copy replaces the delivered word with "+word+" just after this sample.","224, 220, 219");
  if(exchange){
    const packet=sim.read(770,28,4);
    check(packet===(flag?"0101":"0010"));
    for(let k=0;k<770;k++)check(sim.read(k,28,4)!=="0101");
    add(770,28,4,[0,1,2,3],"Packet",flag?"The first 0101 arrives":"The packet is absent",
      "The receiver has completed 35 laps. Signals to its west are identical through this tick. "+
      (control===null?"The last two generated bits pick the path.":"After sampling, the comparison sets the word to "+(control?"0101":"0010")+"."),"Sites 28 to 31");
    if(rewrite===836)add(792,21,5,[0,3,4],"Wait","Two more laps",
      "The receiver writes 11 and repeats the loop twice before its exit.","21, 24, 25");
  }else{
    add(704,63,1,[0],"Relay","A single cell selects the path",
      "The stationary queue has finished 32 laps. "+(control===null?"The relay is high exactly for 100.":"After sampling, set the relay to "+control+" on this copy."),"Site 63");
    const pulse=sim.read(904,28,4);
    check((pulse==="0101")===(rewrite===924));
    add(904,28,4,[0,1,2,3],"Pulse",pulse==="0101"?"A stop word arrives":"The stop word is absent",
      "In a continuing lap, inserting 0101 at these sites can force a stop at any phase. In the ordinary run the release has already begun when 0101 appears.","28 to 31");
    if(rewrite!==924)add(924,21,5,[0,3,4],"Wait","Four more laps","The control still selects 11 here. Four more laps precede the exit.","21, 24, 25");
  }
  add(rewrite,21,5,[0,3,4],"Write","Write 10 after "+rewrite/22+" laps",
    "Three lows make the singleton write 10 in place of its usual 11. The queue now drains.","21, 24, 25");
  for(const r of turns.slice(-3))add(r.t,10,12,[0,4,6,9,11],"Read",r.q?"Tape "+r.q:"Tape empty",
    r.q?"The next command just removes the head.":"Keep watching the oscillator for an extra high.","Tape code");
  add(report,3,1,[0],"Alarm","The extra high completes 11101",
    "Site 3 gives the unique 11101. Every tested setting reaches this alarm. The delivery changes when it happens.","Site 3");
  add(1188,3,1,[0],"End","Clock reported at "+report,"Choose a different generated word or change the receiver input in a separate copy.","Site 3");
  return finish(sim,{...p,flip:false},events,{span:76,siteAxis:true,canFlip:false,comparison:rewrite,
    tripwire:{exchange,word,control,flag,clock,turns,rewrite,empty,report}});
}

export function tripwirePanel(s){
  const {word,control,rewrite,empty,report,exchange}=s.tripwire;
  const choice=(label,value,active)=>`<button data-loop-input="${value}" data-loop-at="0" aria-pressed="${active}">${label}</button>`;
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Tripwire · moving sender and fixed queue</h3><span data-tw-run></span></div>
    <div class="row"><span>Delivery</span>${Array.from({length:8},(_,i)=>i.toString(2).padStart(3,"0")).map(v=>choice(v,v,v===word&&control===null)).join("")}</div>
    <div class="row"><span>${exchange?"Packet at 770":"Relay at 704"}</span>${choice("Automatic",word,control===null)}${[0,1].map(v=>choice(exchange?(v?"0101":"0010"):"Set "+v,word+"/"+v,control===v)).join("")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Stationary queue</h3><b data-tw-laps></b></div>
        <div><span>Last read</span><b data-tw-last></b></div>
        <div><span>Tape</span><b data-tw-tape></b></div>
        <div><span>Action</span><b data-tw-action></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Signal</h3><b data-tw-sent></b></div>
        <div><span>${exchange?"Packet · 28–31":"Relay · 63"}</span><b data-tw-relay></b></div>
        <div><span>Clock · 3</span><b data-tw-column></b></div>
        <div><span>Alarm · 11101</span><b data-tw-report></b></div>
      </div>
    </div>
    <div class="row"><span>Jump to</span>${[[154,"Delivery"],...(exchange?[[770,"Packet"]]:[[704,"Relay"],[904,"Pulse"]]),[rewrite,"Write 10"],[empty,"Empty"],[report,"Alarm"]].map(([t,label])=>`<button data-pass="${t}">${label}</button>`).join("")}</div>
    <small>100 with automatic delivery is the ordinary orbit. Other settings compare copies just after a sample. All of them eventually signal.</small>
  </div>`;
}

export function displayTripwire(panel,s,t){
  const {clock,turns,report,word,control,flag,rewrite,exchange}=s.tripwire;
  const put=(i,v)=>panel.querySelector("[data-tw-"+i+"]").textContent=v;
  const r=turns.findLast(e=>e.t<=t);
  put("run",control===null&&word===key?"Ordinary":"Diagnostic copy");
  put("laps",Math.floor(Math.min(t,rewrite)/22)+" laps");put("last","Tick "+r.t);
  put("tape",r.q||"ε");put("action",!r.q?"Stop":r.write?"Write "+r.write:"Pop");
  put("sent",t<154?"Waiting":word);const read=v=>exchange?(v?"0101":"0010"):String(v);
  put("relay",t<(exchange?770:704)?"—":control===null?read(flag):read(flag)+" → "+read(control));
  put("column",clock.slice(Math.max(0,t-10),t+1).padStart(11,"·"));
  put("report",t<report?"Quiet":"Tick "+report);
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
