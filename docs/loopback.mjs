// Fixed tables (ε, 11) and (ε, 01). Read a live return at −2…0, and independently
// scan site 3 from tick zero. Every diagnostic is a separate orbit.
import {row} from "./engine.mjs";
import {west,tail} from "./halt-chord-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const idle="10101111100";
function pairSeed(w){
  const patch=!w?0x30ac85a8en:w.length===1?0x5a5a8en^(BigInt(w)<<21n):
    0x1e00a5a8en^(BigInt(w[0])*0x62a00000n)^(BigInt(1-w[1])*0x8400000n);
  return row(west+little(patch,35),-4,tail);
}

// QuickStopTripletCode. The low bit of the 50-bit patch is at site 1.
const patches={
  "":0xf4c11a8en,0:0x10130en,1:0x50130en,
  "00":0x20f698en,"01":0x1aaa5a8en,10:0x24f698en,11:0x246a5a8en,
  "000":0x7580b164en,"001":0x7580f164en,"010":0x1e4f98a2c18en,"011":0x24bae570en,
  100:0x424281cen,101:0x424681cen,110:0x3873fff62c18en,111:0x100fee570en,
};
const vacant=[[5,4],[5,21],[6,61],[7,5],[8,52],[8,244],[9,106],[10,116],[12,362]];
function tripleRead(bit){
  let v=0;
  for(let j=0;j<12;j++)v|=bit(7+j)<<j;
  if(vacant.some(([n,word])=>(v&((1<<n)-1))===word))return "";
  return String(bit(23))+(bit(21)?"":String(bit(22))+(bit(12)||bit(14)?"":bit(19)));
}
const edits=w=>/^[01]10$/.test(w)?[23]:/^[01]11$/.test(w)?[11,24]:/^00[01]$/.test(w)?[22]:[];
export function triplet(p){
  if(p.word==="LIMIT")return flagLimit(p);
  const m=/^(-|[01]{1,3})(?:\/(11|22|23|24))?$/.exec(p.word);
  if(!m)throw Error("Enter up to three bits or − for empty. Try 011/24 for a diagnostic.");
  const w=m[1].replace("-",""),pin=Number(m[2]??0);
  if(pin&&!edits(w).includes(pin))throw Error("Choose a listed one-cell test, such as 010/23, 011/11, 011/24 or 000/22.");
  return stationary(p,w,pin,0,true);
}
export function loopback(p){
  const m=/^(-|[01]{1,2})(?:\/(22|23|24)(?:\/(\d{1,2}))?)?$/.exec(p.word);
  if(!m)throw Error("Enter at most two bits or − for empty. Try 01/23 for a diagnostic.");
  const w=m[1].replace("-",""),pin=Number(m[2]??0),lap=Number(m[3]??0);
  if(pin&&w!=="01"&&w!=="11")throw Error("Use 01 or 11 for a one-cell comparison.");
  return stationary(p,w,pin,lap,false);
}
function stationary(p,w,pin,lap,triple){
  const live=w==="01"||w==="11",pair=triple?"01":"11";
  const change=pin?22*lap+(!triple&&pin===23?22:11):null;
  const end=Math.max(110,22*lap+88);
  const seed=triple?row(west+little(patches[w],50),-4,tail):pairSeed(w);
  const sim=packedOrbit(seed,end,-130,180,pin?new Map([[change,pin]]):undefined);
  const clock=[],turns=[],events=[];
  let empty=null,alarm=null,expected=w,broken=null;
  for(let t=0;t<=end;t++){
    clock.push(sim.cell(t,3));
    if(broken===null&&clock[t]!==Number(idle[t%11]))broken=t;
    const hit=t>=4&&clock.slice(-5).join("")==="11101";
    check(hit===(sim.read(t,0,5)==="11011"));
    if(hit){
      check(alarm===null);
      alarm=t;
      events.push(point(sim,t,0,5,[0,1,2,3,4],"High","The clock gives an extra high",
        "Read 11101 down site 3. This is the first disagreement with its eleven-tick rhythm, 21 ticks after the tape emptied.","Alarm face"));
    }
    if(empty!==null)continue;
    const marked=sim.read(t,-2,3)==="001";
    check(marked===(t%11===0));
    if(!marked)continue;
    const bit=x=>sim.cell(t,x)^Number(t===change&&x===pin);
    const tape=triple?tripleRead(bit):!bit(18)?"":String(bit(22))+(bit(21)?"":1-bit(23));
    const append=!!(tape&&(triple?bit(23)&&bit(11)!==bit(24):bit(21)&&bit(22)&&bit(24)));
    if(triple&&t===change){
      if(pin===23)expected="0"+expected[1];
      if(pin===22)expected="0"+(1-expected[1]);
    }else if(t===change&&pin!==24)expected=pin===22?"0":"10";
    check(tape===expected);
    check(append===(t%22===11&&tape[0]==="1"&&!(t===change&&(pin===24||pin===11))));
    turns.push({t,tape,append});
    if(!tape)empty=t;
    const next=tape.slice(1)+(append?pair:"");
    const vacant=triple?"The cells starting at 7 match an empty prefix. ":"Site 18 is low. ";
    const gate=triple?"The head is one and sites 11 and 24 differ. Write 01 behind the remaining data. ":
      "Sites 21, 22 and 24 are all high. Append two ones. ";
    const detail=!tape?vacant+"No more commands execute. Keep watching site 3.":
      (append?gate:"Consume the head without appending. ")+
      "The next tape will be "+(next||"empty")+".";
    const where=triple?[7,18,[16,15,12,4,17],"23, 22, 19, 11, 24"]:[18,7,[0,3,4,5,6],"18, 21, 22, 23, 24"];
    events.push(point(sim,t,where[0],where[1],where[2],String(t/11),
      !tape?"Empty tape":(t===change?"After edit · ":"Tape ")+tape+(append?" · append "+pair:" · pop"),
      (t===change?"The grid shows the original sample. This copy flips site "+pin+" immediately afterward. ":"")+detail,
      where[3]));
    expected=next;
  }
  check(alarm===broken&&alarm===(empty===null?null:empty+21));
  if(alarm!==null)events.push(point(sim,end,3,1,[0],"End","The clock has reported",
    "The first and only 11101 at site 3 ended at tick "+alarm+".","Site 3"));
  return finish(sim,{...p,flip:false},events,{span:68,siteAxis:true,center:()=>11,
    canFlip:false,comparison:alarm??44,loopback:{clock,alarm,turns,empty,change,pin,w,live,lap,triple,pair}});
}

// A separate orbit for the sharp bound. It has no tape interpretation.
function flagLimit(p){
  const sim=packedOrbit(row(west+little(0x3fe44974en,50),-4,tail),66,-130,180);
  const events=Array.from({length:7},(_,j)=>{
    const t=11*j;
    const word=parseInt([...sim.read(t,7,5)].reverse().join(""),2);
    check(![0,8,14,18,22,24,30].includes(word));
    check(sim.read(t,-2,3)==="001"&&sim.cell(t,12)===(j===6?1:0)&&sim.cell(t,14)===sim.cell(t,12));
    return point(sim,t,7,8,[5,7],String(j+1),j===6?"Both flags rise":"Both flags low",
      j===6?"The seventh test fails. A proof rules out seven successes for every allowed eastern continuation.":
        "The test at sites 7 through 11 misses. Sites 12 and 14 both read zero. This example tests the flags alone.","12 and 14");
  });
  return finish(sim,{...p,flip:false},events,{span:68,siteAxis:true,center:()=>11,canFlip:false,
    loopback:{limit:true,triple:true}});
}

export function loopbackPanel(s){
  const {live,w,pin,triple,pair}=s.loopback;
  const choice=(label,word,active,t)=>`<button data-loop-input="${word}" data-loop-at="${t}" aria-pressed="${active}">${label}</button>`;
  if(s.loopback.limit)return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Length flag test · sites 12 and 14</h3><b data-limit-read></b></div>
    <div class="row"><span>Trial ticks</span>${s.events.map(e=>`<button data-pass="${e.tick}">${e.tick}</button>`).join("")}</div>
    <p data-limit-info></p>
    <small>Only the flags are under test. No queue data is encoded in this example.</small>
    ${choice("Back to the three-slot queue","010",false,0)}
  </div>`;
  const words=["","0","1","00","01","10","11"];
  if(triple)words.push("000","001","010","011","100","101","110","111");
  const pins=triple?edits(w):live?[22,23,24]:[];
  const labels=triple?{11:"Rule",22:"Second",23:"Head",24:"Rule"}:{22:"Head",23:"Rear",24:"Rule"};
  const tip=triple&&w.length===3?w[1]==="1"?"The original third bit stays ahead of the new 01. Compare the write at 11 with the read at 22.":"Watch the third bit move from site 19 to 22 and then to 23.":
    live?"The ordinary run rewrites and rereads "+pair+" forever.":"Choose 01 or 11 to see a repeating write.";
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Stationary queue · ${triple?"three":"two"} slots</h3><span data-loop-marker></span></div>
    <div class="row"><span>Input</span>${words.map(v=>choice(v||"ε",v||"-",w===v&&!pin,0)).join("")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Last command boundary</h3><b data-loop-date></b></div>
        <div><span>Tape</span><b data-loop-tape></b></div>
        <div><span>Head · ${triple?23:22}</span><b data-loop-head></b></div>
        <div><span>Second · ${triple?"22":"inverse of 23"}</span><b data-loop-rear></b></div>
        ${triple?"<div><span>Third · 19</span><b data-loop-third></b></div>":""}
        <div class="reel-history"><span>Action</span><b data-loop-act></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Oscillator · site 3</h3><b data-loop-status></b></div>
        <div><span>Expected</span><b data-loop-expected></b></div>
        <div><span>Last 11 ticks</span><b data-loop-column></b></div>
        <div class="reel-history"><span>Alarm · 11101</span><b data-loop-hit></b></div>
      </div>
    </div>
    <div class="row"><span>Visits</span>${s.loopback.turns.slice(-12).map(({t})=>`<button data-pass="${t}">${t}</button>`).join("")}
    ${s.loopback.alarm===null?"":`<button data-pass="${s.loopback.alarm}">Alarm · ${s.loopback.alarm}</button>`}</div>
    ${pins.length?`<div class="row"><span>Flip once</span>${pins.map(x=>choice(labels[x]+" · "+x,w+"/"+x,pin===x,!triple&&x===23?22:11)).join("")}</div>`:""}
    <small>${pin?"Diagnostic copy. Site "+pin+" changes after the sample at tick "+s.loopback.change+". The tape display includes the change.":tip}
    The alarm reads site 3 on every tick, even between commands.</small>
    ${triple?choice("Test the length flags","LIMIT",false,0):""}
  </div>`;
}

export function displayLoopback(panel,s,t){
  for(const btn of panel.querySelectorAll("[data-pass]"))btn.setAttribute("aria-pressed",String(Number(btn.dataset.pass)===t));
  if(s.loopback.limit){
    panel.querySelector("[data-limit-read]").textContent=String(s.cell(t,12))+s.cell(t,14);
    panel.querySelector("[data-limit-info]").textContent=t===66?"Trial 7 fails. The two flags are high.":
      "Successful trials so far · "+(1+Math.floor(t/11))+" of 6. Only the readings at eleven-tick intervals count.";
    return;
  }
  const {clock,alarm,turns,empty}=s.loopback;
  const r=turns.findLast(v=>v.t<=t);
  const put=(k,v)=>{panel.querySelector("[data-loop-"+k+"]").textContent=v;};
  const lost=alarm!==null&&t>=alarm;
  put("marker",empty!==null&&t>=empty?"Stopped":r.t===t?"001 · read now":"Next read in "+(r.t+11-t));
  put("date","Tick "+r.t);
  put("tape",r.tape||"ε");
  put("head",r.tape[0]??"—");
  put("rear",r.tape[1]??"—");
  if(s.loopback.triple)put("third",r.tape[2]??"—");
  put("act",!r.tape?"Stop":r.append?"Pop + write "+s.loopback.pair:"Pop");
  put("status",lost?"Broken":"In phase");
  const first=Math.max(0,t-10);
  put("column",clock.slice(first,t+1).join("").padStart(11,"·"));
  put("expected",clock.slice(first,t+1).map((_,j)=>idle[(first+j)%11]).join("").padStart(11,"·"));
  put("hit",lost?"Tick "+alarm:"Quiet");
}
