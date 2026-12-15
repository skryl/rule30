// The fixed table (ε, 11). Read a live return at −2…0, and independently
// scan site 3 from tick zero. Every diagnostic is a separate orbit.
import {row} from "./engine.mjs";
import {west,tail} from "./halt-chord-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const idle="10101111100";
function seed(w){
  const patch=!w?0x30ac85a8en:w.length===1?0x5a5a8en^(BigInt(w)<<21n):
    0x1e00a5a8en^(BigInt(w[0])*0x62a00000n)^(BigInt(1-w[1])*0x8400000n);
  return row(west+little(patch,35),-4,tail);
}

export function loopback(p){
  const m=/^(-|[01]{1,2})(?:\/(22|23|24)(?:\/(\d{1,2}))?)?$/.exec(p.word);
  if(!m)throw Error("Enter at most two bits or − for empty. Try 01/23 for a diagnostic.");
  const w=m[1].replace("-",""),pin=Number(m[2]??0),lap=Number(m[3]??0);
  const live=w==="01"||w==="11";
  if(pin&&!live)throw Error("Use 01 or 11 for a one-cell comparison.");
  const change=pin?22*lap+(pin===23?22:11):null;
  const end=Math.max(110,22*lap+88);
  const sim=packedOrbit(seed(w),end,-130,180,pin?new Map([[change,pin]]):undefined);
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
    const tape=!bit(18)?"":String(bit(22))+(bit(21)?"":1-bit(23));
    const append=!!(tape&&bit(21)&&bit(22)&&bit(24));
    if(t===change&&pin!==24)expected=pin===22?"0":"10";
    check(tape===expected);
    check(append===(t%22===11&&tape[0]==="1"&&!(t===change&&pin===24)));
    turns.push({t,tape,append});
    if(!tape)empty=t;
    const next=tape.slice(1)+(append?"11":"");
    const detail=!tape?"Site 18 is low. No more commands execute. Keep watching site 3.":
      (append?"Sites 21, 22 and 24 are all high. Append two ones. ":"Consume the head without appending. ")+
      "The next tape will be "+(next||"empty")+".";
    events.push(point(sim,t,18,7,[0,3,4,5,6],String(t/11),
      !tape?"Empty tape":(t===change?"After edit · ":"Tape ")+tape+(append?" · append 11":" · pop"),
      (t===change?"The grid shows the original sample. This copy flips site "+pin+" immediately afterward. ":"")+detail,
      "18, 21, 22, 23, 24"));
    expected=next;
  }
  check(alarm===broken&&alarm===(empty===null?null:empty+21));
  if(alarm!==null)events.push(point(sim,end,3,1,[0],"End","The clock has reported",
    "The first and only 11101 at site 3 ended at tick "+alarm+".","Site 3"));
  return finish(sim,{...p,flip:false},events,{span:68,siteAxis:true,center:()=>11,
    canFlip:false,comparison:alarm??44,loopback:{clock,alarm,turns,empty,change,pin,w,live,lap}});
}

export function loopbackPanel(s){
  const {live,w,pin,lap}=s.loopback;
  const choice=(label,word,active,t)=>`<button data-loop-input="${word}" data-loop-at="${t}" aria-pressed="${active}">${label}</button>`;
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Stationary queue · two slots</h3><span data-loop-marker></span></div>
    <div class="row"><span>Input</span>${["","0","1","00","01","10","11"].map(v=>choice(v||"ε",v||"-",w===v&&!pin,0)).join("")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Last command boundary</h3><b data-loop-date></b></div>
        <div><span>Tape</span><b data-loop-tape></b></div>
        <div><span>Head · 22</span><b data-loop-head></b></div>
        <div><span>Second · inverse of 23</span><b data-loop-rear></b></div>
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
    ${live?`<div class="row"><span>Flip once</span>${choice("Head · 22",w+"/22",pin===22,11)}${choice("Rear · 23",w+"/23",pin===23,22)}${choice("Rule · 24",w+"/24",pin===24,11)}</div>`:""}
    <small>${pin?"Diagnostic copy. Site "+pin+" changes after the sample at tick "+s.loopback.change+". The tape display includes the change.":live?"The ordinary run rewrites and rereads 11 forever. Try a one-cell change in a separate copy.":"Choose 01 or 11 to see a repeating write."}
    The alarm reads site 3 on every tick, even between commands.</small>
  </div>`;
}

export function displayLoopback(panel,s,t){
  const {clock,alarm,turns,empty}=s.loopback;
  const r=turns.findLast(v=>v.t<=t);
  const put=(k,v)=>{panel.querySelector("[data-loop-"+k+"]").textContent=v;};
  const lost=alarm!==null&&t>=alarm;
  put("marker",empty!==null&&t>=empty?"Stopped":r.t===t?"001 · read now":"Next read in "+(r.t+11-t));
  put("date","Tick "+r.t);
  put("tape",r.tape||"ε");
  put("head",r.tape[0]??"—");
  put("rear",r.tape[1]??"—");
  put("act",!r.tape?"Stop":r.append?"Pop + write 11":"Pop");
  put("status",lost?"Broken":"In phase");
  const first=Math.max(0,t-10);
  put("column",clock.slice(first,t+1).join("").padStart(11,"·"));
  put("expected",clock.slice(first,t+1).map((_,j)=>idle[(first+j)%11]).join("").padStart(11,"·"));
  put("hit",lost?"Tick "+alarm:"Quiet");
  for(const btn of panel.querySelectorAll("[data-pass]"))btn.setAttribute("aria-pressed",String(Number(btn.dataset.pass)===t));
}
