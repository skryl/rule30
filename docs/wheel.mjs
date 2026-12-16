import {wheel as code} from "./wheel-data.mjs";
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";
import {unpack} from "./holly.mjs";

const period=206750,port=16856,pin=16868,entry=period-11,end=period*2+16075;
const blocks=code.packets.map(x=>little(x,8));
let program;
function seed(bits){
  program??=unpack(code.program,port-code.start);
  return row(program+blocks[parseInt(bits,2)],code.start);
}

export function wheelSeed(word){
  const m=/^([01]{2})(?:\/(1|2))?$/.exec(word);
  if(!m)throw Error("Choose two bits. Add /1 or /2 to invert one incoming bit in a diagnostic copy.");
  const input=m[1],edit=m[2]?Number(m[2])-1:null;
  const changes=edit===null?undefined:new Map([[entry+edit*period,pin]]);
  return {initial:seed(input),changes,input,edit};
}

export function wheelRun(p){
  const {initial,changes,input,edit}=wheelSeed(p.word);
  const sim=packedOrbit(initial,end,-650,17540,changes,0);
  const events=[],turns=[],hits=[],expectedHits=[];
  const z=sim.trace;
  for(let i=0;i+153006<=end;i++)
    if(z[i]!==z[i+101]&&z[i]!==z[i+884]&&z[i+152905]!==z[i+153006])hits.push(i+153006);
  let expected=input;
  for(let k=0;k<=2;k++){
    const t=k*period,packet=sim.read(t,port,8),pair=packet[4]+packet[7];
    const head=sim.cell(t+16075,1733),wait=Number(pair[1]),mask=1-k;
    check(expected===pair&&packet===blocks[parseInt(pair,2)]);
    check(head===Number(pair[0])&&sim.cell(t+15977,1640)===head);
    const turn={t,pair,k,head,wait,mask};
    turns.push(turn);
    events.push(point(sim,t,port,8,[4,7],"Pair","Head "+head+" · waiting "+wait,
      k?"The previous waiting bit is now the head. The incoming bit occupies the other slot.":"The same two cells carry the head and waiting item on every turn.","16,860 and 16,863"));
    events.push(point(sim,t+15977,1640,1,[0],"Write","The head reaches the writer",
      "The current head controls this one physical site. Follow the same bit to 1,733.","Writer"));
    events.push(point(sim,t+16075,1733,1,[0],"Child","Read "+head+" at the child",
      k===2?"The first arrival has returned. Compare a run with that admission inverted.":
        "This bit will combine with the programmed "+mask+" using XOR. The waiting bit stays ahead of the result.","Site 1,733"));
    if(k===2)break;
    if(pair==="00")expectedHits.push(t+177622);
    const arriving=head^mask,raw=sim.cell(t+entry,pin),edited=edit===k;
    check(raw===(1-arriving));
    const home=sim.read(t+194945,port,8),recoded=sim.read(t+period-19,port+11,8);
    check(home===blocks[wait*2+arriving]&&recoded===blocks[[2,3,0,1][wait*2+arriving]]);
    turn.raw=raw;
    expected=String(wait)+(arriving^Number(edited));
    events.push(point(sim,t+177622,0,1,[0],"Test",pair==="00"?"Five readings signal 00":"No 00 signal",
      "A comparison of five samples at site 0 identifies state 00 in this XOR program. The program continues even when it reports.","Site 0"));
    events.push(point(sim,t+194945,port,8,[4,7],"Map","The next pair forms",
      "The new pair has the waiting bit first, followed by "+head+" XOR "+mask+".","Transformed packet"));
    events.push(point(sim,t+period-19,port+11,8,[4,7],"Guide","The packet moves eleven sites",
      "The guide brings a recoded packet into contact with the fixed receiving cells.","Recoded packet"));
    check(sim.cell(t+entry,16863)===wait);
    events.push(point(sim,t+entry,16845,24,[18,23],"Pin","Waiting "+wait+" · incoming "+arriving,
      "Site 16,868 carries the inverse of the incoming bit. "+(edited?"This separate diagnostic flips the pin immediately after this sample.":"Eleven ticks later the two slots are ready again."),"16,863 and 16,868"));
  }
  check(hits.join()===expectedHits.join());
  return finish(sim,{...p,flip:false},events,{span:84,siteAxis:true,canFlip:false,
    comparison:entry,wheel:{input,turns,hits,edit}});
}

export function wheelPanel(s){
  const {input,edit}=s.wheel;
  const choice=(label,value,active)=>`<button data-loop-input="${value}" data-loop-at="0" aria-pressed="${active}">${label}</button>`;
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Two-slot queue · two arrivals</h3><span data-wheel-phase></span></div>
    <div class="row"><span>Input</span>${["00","01","10","11"].map(v=>choice(v,v,input===v&&edit===null)).join("")}
    <span>Invert arrival</span>${choice("First",input+"/1",edit===0)}${choice("Second",input+"/2",edit===1)}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Latest packet</h3><b data-wheel-tick></b></div>
        <div><span>Head · waiting</span><b data-wheel-pair></b></div>
        <div><span>Operation</span><b data-wheel-op></b></div>
        <div><span>Pin at 16,868</span><b data-wheel-pin></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Readback</h3><b data-wheel-edited></b></div>
        <div><span>Packet history</span><b data-wheel-log></b></div>
        <div><span>Child at 1,733</span><b data-wheel-child></b></div>
        <div><span>State 00 detected</span><b data-wheel-hit></b></div>
      </div>
    </div>
    <div class="row"><span>Jump to</span>${[[0,"Start"],[entry,"First pin"],[period,"Read"],[period+entry,"Second pin"],[2*period,"Read"],[end,"Child"]].map(([t,label])=>`<button data-pass="${t}">${label}</button>`).join("")}</div>
    <small>Try 10, jump to Child and invert the first arrival. The middle read is still 0. The third one now changes. Site 0 signals state 00 here. This XOR program keeps running.</small>
  </div>`;
}
export function displayWheel(panel,s,t){
  const {turns,hits,edit}=s.wheel;
  const k=Math.floor(t/period),turn=turns[k],delta=t-turn.t;
  const put=(i,v)=>panel.querySelector("[data-wheel-"+i+"]").textContent=v;
  put("phase",k===2?"Readback":"Turn "+(k+1)+" · +"+delta);
  put("tick","Tick "+turn.t);
  put("pair",turn.pair.split("").join(" · "));
  put("op",k<2?"Head XOR "+turn.mask:"End of program");
  put("pin",delta<entry?"—":turn.raw+(edit===k?" → "+(1-turn.raw):""));
  put("edited",edit===null?"Ordinary":"Invert "+(edit+1));
  put("log",turns.slice(0,k+1).map(v=>v.pair).join(" → "));
  put("child",turns.filter(v=>t>=v.t+16075).map(v=>v.head).join(" → ")||"—");
  put("hit",hits[0]<=t?"Tick "+hits[0]:"Quiet");
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
