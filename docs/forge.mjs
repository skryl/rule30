// The initial strip table is ForwardLoomForgePins. No generated
// symbols or alarm times are used to choose the input templates.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

const P=272,alarm="11011110011";
const strips=[
  0x50daf152e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213decan,
  0x50daf150e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213decan,
  0xb4f7b82f3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213decan,
  0xb4f7b82d3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213decan,
  0xb4f7b82d352ca50daf150e2118c3884630e2118c3884630e2118c3884630e213decan,
  0x50d471b9e213deca50daf152e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3decan,
  0x50d471b9e213deca50daf150e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3decan
].map(w=>little(w,P));
const lane=(n,i)=>n%2&&i%2?-64:0;
function seed(bits){
  const data=[...bits].map((v,i)=>strips[(lane(bits.length,i)?5:i%2?0:2)+Number(v)]).reverse().join("");
  return row(data,28-2*P*bits.length,[...strips[0]].reverse().join(""),strips[0]);
}

function decode(sim,t,x){
  const a=sim.cell(t,x),b=sim.cell(t,x+6);
  check(sim.cell(t,x+2)===b&&(!a||b));
  return b?String(a)+"1":"";
}

export function forgeRun(p){
  const w=p.word==="-"?"":p.word,n=w.length;
  if(!/^[01]{0,24}$/.test(w))throw Error("Use at most 24 bits or − for empty.");
  const end=P*(2*n+1),origin=-n*P;
  const sim=packedOrbit(seed(w),end,origin-700,650);
  const reports=[],events=[],records=[],hits=[],valid=[];
  const quiet=[...w].every((v,i)=>v==="0"||i%2);
  for(let t=0;t<=end;t++)if(sim.read(t,-10,11)===alarm)hits.push(t);
  if(quiet)for(let t=0;t<=end;t++)if(sim.read(t,64,9)==="111010101")valid.push(t);
  let step=n;
  for(let i=0;i<n;i++){
    const t=P*i,d=lane(n,i),q=origin+d,b=sim.cell(t+7,q);
    const issued=decode(sim,t+9,q),date=t+P*n+9;
    const a=sim.cell(t,q-9);
    check(a===1-i%2&&b===1-sim.cell(t,q-3)&&b===Number(w[i]));
    check(issued===(b?a?"11":"01":""));
    check(decode(sim,date,d)===issued);
    const mark=issued==="11"?date:issued&&d?date+58:null;
    if(mark!==null)reports.push({i,t:mark,step:d?step+1:i});
    step+=issued.length;
    records.push({i,t,q,d,b,issued,date,mark});
    events.push(point(sim,t,q-9,7,[0,6],String(i),"Command "+i+" · "+(a?"11":"01"),
      "Read the phase and the inverted input. The current head is at "+q+".","Rule and inverse input"));
    events.push(point(sim,t+7,q,1,[0],"Read","Head reads "+b,
      b?"The next two ticks form the indicated pair.":"Leave this output slot vacant.","Head"));
    events.push(point(sim,t+9,q,7,[0,6],"Write",issued?"Write "+issued:"Vacant slot",
      "A one six sites after the first digit makes this slot an actual pair. It travels right toward the receiver.","Packet"));
  }
  check(hits.join()===reports.map(r=>r.t).join());
  if(quiet)check(valid.join()===records.filter(r=>r.issued&&!r.d).map(r=>r.date+58).join());
  const stored=records.map(({i,d})=>decode(sim,n*P+9,-i*P+d));
  check(stored.every((v,i)=>v===records[i].issued));
  const sound=t=>{
    const report=reports.find(r=>r.t===t);
    return point(sim,t,-10,11,[0,1,2,3,4,5,6,7,8,9,10],"Mark",
      "Rule 11 issued · step "+report.step,
      "The fixed 11-cell alarm matches for record "+report.i+". It reports a write, even if the queue keeps running.","Sites −10…0");
  };
  if(!n)events.push(point(sim,0,-10,11,[10],"Input","Empty input","The initial row has the blank strip everywhere.","Site 0"));
  for(const {i,date,d,mark,issued} of records){
    events.push(mark===date?sound(date):point(sim,date,d,7,[0,6],"Read "+i,issued?"Packet "+issued+" returns":"Empty slot arrives",
      i===0?"This single row now holds every generated packet in order.":"The receiving head sees the actual slot from record "+i+".","Packet"));
    if(quiet&&issued&&!d){
      check(sim.read(date+58,62,3)[0]==="0");
      events.push(point(sim,date+58,64,9,[0,1,2,3,4,5,6,7,8],"Valid","A new 01 is present",
        "The second digit of the returning pair caused another 01 write. This nine-cell word recognizes the ordinary output. The 11 alarm stays quiet.","Sites 64…72"));
    }
    if(d){
      check(sim.read(date+57,-1,3)===(issued?"100":"000"));
      events.push(point(sim,date+57,-1,3,[0,1,2],"Gate",issued?"A generated one reaches site −1":"No returning bit",
        "The next Rule 30 update gives the value at site 0. A high at −1 issues the second-generation mark.","Sites −1…1"));
      if(mark!==null)events.push(sound(mark));
    }
  }
  events.push(point(sim,end,-10,11,[10],"End","End of the return pass",
    "The physical matches follow the order of the original records. They can arrive in a different order from the source commands.","Site 0"));
  return finish(sim,{...p,flip:false},events,{span:83,siteAxis:true,canFlip:false,
    comparison:hits[0]??end,forge:{w,records,reports,stored,valid}});
}

export function forgePanel(s){
  const {w,records,reports,valid}=s.forge;
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Forge · generated packets</h3><span data-forge-phase></span></div>
    <div class="row"><span>Input</span>${["01010","010100","011","1","000","-"].map(v=>`<button data-loop-input="${v}" data-loop-at="0" aria-pressed="${(w||"-")===v}">${v==="-"?"ε":v}</button>`).join("")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Sender</h3><b data-forge-head></b></div>
        <div><span>Unread input</span><b data-forge-rest></b></div>
        <div><span>Slots written</span><b data-forge-slots></b></div>
        <div><span>New tape</span><b data-forge-tape></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Receiver</h3><b data-forge-place></b></div>
        <div><span>Packets received</span><b data-forge-read></b></div>
        <div><span>Sites −10…0</span><b data-forge-alarm></b></div>
        <div><span>Reports so far</span><b data-forge-reports></b></div>
      </div>
    </div>
    ${records.length?`<div class="row"><span>Record</span>${records.map(r=>`<button data-pass="${r.t+9}">${r.i}</button>`).join("")}</div>
    <div class="row"><span>Jump to</span><button data-pass="${w.length*P+9}">All slots</button>
    ${valid.map(t=>`<button data-pass="${t}">Valid · ${t}</button>`).join("")}${reports.map(r=>`<button data-pass="${r.t}">Step ${r.step} · ${r.t}</button>`).join("")}</div>`:""}
    <small>Each occupied slot contains two bits. A dot means no write. The detector looks for 11011110011 on every tick. It reports an 11 write, even on an endless run.</small>
  </div>`;
}

export function displayForge(panel,s,t){
  const {w,records,reports,stored}=s.forge;
  const k=Math.floor(t/P),out=records.filter(r=>r.t+9<=t);
  const seen=records.filter(r=>r.date<=t);
  const put=(i,v)=>panel.querySelector("[data-forge-"+i+"]").textContent=v;
  put("phase",k<w.length?"Sending":k<2*w.length?"Receiving":"Pass complete");
  put("head",records[k]?.q??"—");put("rest",w.slice(out.length)||"ε");
  put("slots",out.map(r=>r.issued||"·").join(" ")||"—");
  put("tape",out.length<w.length?"Building":stored.join("")||"ε");
  put("place",records[k-w.length]?.d??"—");
  put("read",seen.map(r=>r.issued||"·").join(" ")||"—");
  put("alarm",s.read(t,-10,11));put("reports",reports.filter(r=>r.t<=t).map(r=>r.t).join(", ")||"Quiet");
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
