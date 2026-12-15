// A compatible strip of 26-site tiles carries preloaded records east.
// Test the literal seven-cell key on every tick at both fixed ports.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const period=442,key="1101000",clock=little(0x13dee0bn,25);
const frame=record=>Array.from({length:17},(_,j)=>clock+
  (j===5?"1":j===16?record[1]:j===15?record[0]:"0")).join("");
const blank=frame("00");
function install(bits){
  // Frame i ends at −442i. The next record is 442 cells farther west.
  const data=frame("01")+[...bits].reverse().map(b=>frame("1"+b)).join("");
  return row(data,1-data.length,[...blank].reverse().join(""),blank);
}

function sample(sim,t,b){
  if(sim.read(t,b+1,7)!==key)return null;
  check(sim.read(t,b-25,25)===clock);
  return ["·","End","0","1"][2*sim.cell(t,b-26)+sim.cell(t,b)];
}

export function reelClock(p){
  if(!/^([01]{1,32}|-)$/.test(p.word))throw Error("Use up to 32 bits or − for an empty queue.");
  const bits=p.word==="-"?"":p.word,end=(bits.length+2)*period;
  const sim=packedOrbit(install(bits),end,-560,1000);
  const reads=[],events=[];
  for(let t=0;t<=end;t++){
    const first=sample(sim,t,0),second=sample(sim,t,period);
    check((first===null)===(second===null));
    if(first===null)continue;
    const j=reads.length;
    check(t===period*j&&second===(reads.at(-1)?.first??"·"));
    reads.push({t,first,second});
    const state=first==="End"?"End marker":first==="·"?"Blank record":"Read "+first+" at site 0";
    const note=first==="End"?"The flag is low and the data cell is high. This is the one end record.":
      first==="·"?"Both pins are low. These slots follow the end of the input.":
      "Site −26 is high, so site 0 holds a data bit. It reads "+first+".";
    events.push(point(sim,t,-26,34,[0,26],String(j),state,note+
      " Sites 1 through 7 read 1101000. The next station is 442 cells east.","Flag and data"));
  }
  check(reads.map(a=>a.first).join("")===bits+"End··");
  const view=finish(sim,p,events,{span:84,siteAxis:true,reel:{bits,reads},
    center:()=>-9,canFlip:false,comparison:bits.length*period});
  view.regions=()=>[[-26,1,"data"],[0,1,"data"],[1,7,"pulse"]];
  return view;
}
export function reelPanel(s){
  const row=(p,label)=>`<div class="reel-record">
    <div><h3>${label} · site ${p}</h3><b data-symbol="${p}"></b></div>
    <div><span>Flag · ${p-26}</span><b data-valid="${p}"></b></div>
    <div><span>Data · ${p}</span><b data-letter="${p}"></b></div>
    <div><span>Key · ${p+1}…${p+7}</span><b data-key="${p}"></b></div>
    <div class="reel-history"><span>Read so far</span><b data-log="${p}"></b></div>
  </div>`;
  return `<section class="choice-chart reel-chart">
    <div class="row spread"><h3>Two fixed read heads</h3><b data-reel-phase></b></div>
    <div class="reel-pair">${row(0,"Head 1")}${row(period,"Head 2")}</div>
    <div class="row"><span>Read at tick</span>${s.reel.reads.map(({t})=>`<button data-pass="${t}">${t}</button>`).join("")}</div>
    <small>A head reads only when its key is 1101000. With a high flag, the data cell holds the next letter. With a low flag, 1 means end and 0 means blank. Every record starts on the input strip.</small>
  </section>`;
}

export function displayReel(panel,s,t){
  const set=(name,p,value)=>{panel.querySelector("[data-"+name+'="'+p+'"]').textContent=value;};
  const records=s.reel.reads;
  for(const p of [0,period]){
    const v=sample(s,t,p),k=p?"second":"first";
    set("symbol",p,v===null?"Waiting":v==="·"?"Blank":v==="End"?"End":"Read "+v);
    set("valid",p,s.cell(t,p-26));
    set("letter",p,s.cell(t,p));
    set("key",p,s.read(t,p+1,7));
    set("log",p,records.filter(r=>r.t<=t&&r[k].length===1&&r[k]!=="·").map(r=>r[k]).join("")||"—");
  }
  const here=sample(s,t,0)!==null;
  panel.querySelector(".reel-chart").classList.toggle("receiving",here);
  panel.querySelector("[data-reel-phase]").textContent=here?"Key matched":"Between reads";
  for(const btn of panel.querySelectorAll("[data-pass]"))
    btn.setAttribute("aria-pressed",String(Number(btn.dataset.pass)===t));
}
