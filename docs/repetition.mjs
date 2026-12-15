// Three adjacent copies select a real packet before the detector sees it.
import {row} from "./engine.mjs";
import {columns} from "./halt-lines.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const rotate=x=>(x>>>11|x<<2)&8191;
const wall=columns(13,rotate(0x13d6),rotate(0x1290),533);
const pulse=little(0xadb,16);
const ticks=Array.from({length:16},(_,i)=>i);
const locks=new Set([39,167,295,423,679,935,1063,1191,1319,1447,1703,1959]);

export function repetitionRun(p){
  const m=/^([01]{3})(?:\/(0|[1-9]|[12][0-9]|3[0-2])(?:\/(N))?)?$/.exec(p.word);
  if(!m)throw Error("Use three binary cells, optionally /0 through /32 for the link count, then /N for a patterned tail.");
  const bits=m[1],links=Number(m[2]??2),noise=!!m[3],d=41*links;
  const header=little(0x9861,16);
  const upper=header.slice(0,2)+bits+header.slice(5);
  const seed=row(little(0x63e6e22f16n,41)+upper+"0".repeat(171),d+1,wall,noise?"011101":"0");
  const end=Math.max(260,170+129*links);
  const sim=packedOrbit(seed,end,-132,d+360,null,0);
  const trace=sim.trace.join("");
  const first=sim.trace.findIndex((v,t)=>t>=13&&v!==sim.trace[t-13]);
  const send=first!==-1,events=[],times=[];
  const put=(t,x,w,taps,id,label,info,role)=>events.push(point(sim,t,x,w,taps,id,label,info,role));
  check(sim.read(0,d+44,3)===bits);
  put(0,d+44,3,[0,1,2],"Input","Three copies of one bit",
    "Only these three cells change when you flip a copy. Rule 30 gets a single starting row and runs on its own.","Copies");
  put(1,d+229,12,ticks.slice(0,12),"Tail","The eastern background",
    "The proof allows everything here and farther east to change afresh on every tick. The switch below tries two initial backgrounds.","Free sites");
  for(let k=0;k<=links;k++){
    const x=d-41*k,t=130+129*k;
    const packet=sim.read(t,x+1,16)===pulse;
    if(packet)times.push(t);
    check(packet===send);
    put(t,x+1,16,ticks,k?"Link "+k:"Send",packet?(k?"Packet at site "+x:"A complete 16-bit packet"):"No packet at site "+x,
      packet?"The same 16 bits arrive at each station. A single wrong input copy changes neither the packet nor its timing.":
        "The 16 bits at this station differ from the packet. Try a second flip to reverse the outcome.","Next 16 sites");
  }
  const locked=locks.has(parseInt([...sim.read(217,d+1,11)].reverse().join(""),2));
  if(!send){
    check(locked);
    put(217,d+1,11,ticks.slice(0,11),"Lock","The sender is sealed",
      "This 11-bit prefix is in a set that returns to itself every 13 ticks. No choice farther east can trigger the receiver.","Lock word");
  }
  const beat=131+129*links;
  check(send===(bits.split("1").length>2));
  check(!send||first===beat&&trace[beat]==="0"&&trace[beat-13]==="1");
  put(beat,0,1,[0],"Beat",send?"Site 0 misses its high":"The high arrives on time",
    "Compare this reading with site 0 thirteen ticks ago. The detector scans the whole column. It never reads the three input cells.","Site 0");
  put(end,0,1,[0],"End",send?"First mismatch at tick "+first:"The clock stays in time",
    "Try all three one-cell errors, then flip a second copy. Two errors change the decision.","Site 0");
  events.sort((a,b)=>a.tick-b.tick);
  return finish(sim,{...p,flip:false},events,{span:78,siteAxis:true,canFlip:false,comparison:beat,
    repetition:{d,bits,links,noise,times,first,beat,trace}});
}

export function repetitionPanel(s){
  const {d,bits,links,noise,beat}=s.repetition;
  const code=(v,n=links,e=noise)=>v+(n===2&&!e?"":"/"+n+(e?"/N":""));
  const choice=(label,value,on,attr="")=>`<button data-loop-input="${value}" data-loop-at="0" aria-pressed="${on}" ${attr}>${label}</button>`;
  const copies=[...bits].map((v,i)=>choice(`<small>Site ${d+44+i}</small><b>${v}</b>`,
    code(bits.slice(0,i)+(1-Number(v))+bits.slice(i+1)),v==="1",
    `data-copy="${i}" aria-label="Flip site ${d+44+i}, now ${v}"`)).join("");
  return `<div class="choice-chart loopback-chart repetition-chart">
    <div class="row spread"><h3>Three copies · one decision</h3><span data-rep-raw>${bits}</span></div>
    <div class="row"><span>Load</span>${choice("Quiet · 000",code("000"),bits==="000")}${choice("Send · 111",code("111"),bits==="111")}</div>
    <div class="rep-copies">${copies}</div>
    <small>Flip one copy. The receiver should give the same answer. Flip another to change it.</small>
    <div class="row"><span>Links</span>${[...new Set([0,2,6,15,links])].map(n=>choice(n,code(bits,n),n===links,"data-distance")).join("")}</div>
    <div class="row"><span>East of site ${d+228}</span>${choice("Blank",code(bits,links,false),!noise)}${choice("011101",code(bits,links,true),noise)}</div>
    <div class="reel-record">
      <div><h3>Site 0 · live clock</h3><b data-rep-status></b></div>
      <svg data-rep-scope viewBox="0 0 306 66" role="img" aria-label="Site 0 now and 13 ticks earlier">
        <text x="0" y="16">Earlier</text><text x="0" y="50">Now</text>
        <path class="rep-then"/><path class="rep-now"/><g></g>
      </svg>
      <div><span>Packet arrivals</span><b data-rep-links></b></div>
      <div><span>First mismatch</span><b data-rep-first></b></div>
    </div>
    <div class="row">${[[0,"Input"],[130,"Send"],[beat-13,"Earlier"],[beat,"Compare"]].map(([t,l])=>`<button data-pass="${t}">${l}</button>`).join("")}</div>
    <small>The repair protects one initial data bit. Keep the framing cells and the clock strip intact.</small>
  </div>`;
}

export function displayRepetition(panel,s,t){
  const {trace,first,times}=s.repetition;
  const show=(key,text)=>panel.querySelector("[data-rep-"+key+"]").textContent=text;
  const fired=first>=0&&t>=first;
  show("status",t<13?"Collecting":fired?"Missing high":"In phase");
  show("links",times.filter(v=>v<=t).length+" / "+(s.repetition.links+1));
  show("first",fired?"Tick "+first:"Quiet");
  const scope=panel.querySelector("[data-rep-scope]");
  const path=(lag,base)=>{
    let d="";
    for(let k=0;k<39;k++){
      const j=t-38+k-lag;
      if(j<0)continue;
      const y=base-16*Number(trace[j]);
      d+=(d?"V"+y:"M"+(68+6*k)+" "+y)+"h6";
    }
    return d;
  };
  scope.querySelector(".rep-then").setAttribute("d",path(13,24));
  scope.querySelector(".rep-now").setAttribute("d",path(0,58));
  const marks=[];
  for(let i=Math.max(13,t-38);i<=t;i++)if(trace[i]!==trace[i-13])
    marks.push(`<rect x="${68+(i-t+38)*6}" y="3" width="6" height="60"/>`);
  scope.querySelector("g").innerHTML=marks.join("");
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=b.hasAttribute("data-distance")?0:t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
