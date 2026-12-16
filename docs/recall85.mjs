// Program one fixed pair of possible arrivals, then give the resumed
// writer fresh data. The alarm itself scans only the column at zero.
import {row} from "./engine.mjs";
import {little} from "./halt.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {stock} from "./station-data.mjs";

const frame=c=>"0111"+c+"111"+"0111".repeat(3);
const even=little(0x1530f363ddc19955fa15a2e182059c6bd9f8an,145);
const side=little(0x114f10000204030008002081123820038040n,145);
const slots=w=>[...w].map(frame).join("");

function install(bit,w){
  let seq=slots("0".repeat(11)+bit+"0".repeat(51))+"1".repeat(208);
  const again=w!==null;
  if(again)seq+=[...even].map(a=>a+"1").join("")+slots(w+"1");
  const tail=again?stock.writing:"10",size=again?31*seq.length/2:4*seq.length+stock.bridge.length;
  const rail=Uint8Array.from({length:size},(_,i)=>+(again?tail[i%155]:stock.bridge[i]??tail[i%2]));
  for(let t=seq.length-1;t>=0;t--){
    let a=+seq[t],b=again&&t>=1468&&t<1758&&t%2===0?+side[(t-1468)/2]:0;
    for(let i=0;i<size;i++){
      const c=rail[i]^(a|b);
      rail[i]=a;b=a;a=c;
    }
  }
  const offset=size%tail.length;
  return row(rail.reverse().join("")+little(106,7),1-size,tail.slice(offset)+tail.slice(0,offset));
}
export function recallRun(p){
  const match=/^([01])(?:\/([01]{1,24}|-))?(\/X)?$/.exec(p.word);
  if(!match)throw Error("Choose 0 or 1. Add /0000111 to resume or /- for an empty continuation. Add /X to invert site 85.");
  const bit=+match[1],edit=!!match[3],w=match[2]?.replace("-","")??null;
  const again=w!==null,end=again?1810+20*w.length:1773;
  const sim=packedOrbit(install(bit,w),end,-166,240,edit?new Map([[1468,85]]):null,0);
  const trace=sim.trace.join(""),start=trace.indexOf("00"),alarm=start<0?null:start+1;
  const seen=sim.cell(1468,85),events=[],records=[];
  const note=(...args)=>events.push(point(sim,...args));
  const at=(t,x,n)=>parseInt([...sim.read(t,x,n)].reverse().join(""),2);
  check(at(224,0,3)===4+bit&&at(240,0,4)===(bit?8:4));
  note(0,1,7,[0,1,2,3,4,5,6],"Start","Prepare a shared comparison",
    "One of 63 raw groups holds a choice. The return mechanism was prepared for the two possible stored words. It is identical on both inputs.","East");
  note(224,0,3,[0],"Admit","Take in "+bit,
    "This is the one uncertain group. A high permits a real second-sweep issue of 0001. A low leaves the slot vacant.","Raw input");
  note(240,0,4,[0,1,2,3],"Write",bit?"The writer emits 0001":"The slot is vacant",
    "There are 51 more vacant groups to come. The physical difference travels east as the writer keeps running.","Record");
  note(1260,0,1,[0],"Clear","The last initial frame ends",
    "The next 208 steps receive a common high. The storage decision is still ahead.","Clock");
  note(1468,85,1,[0],"Store",edit?"Invert just site 85":"The first difference is at site 85",
    "Through site 84 the two full rows now agree, including the entire west. Further east they can differ at many sites."+
    (edit?" Just after this sample, flip one cell.":""),"Stored bit");
  let expected=null;
  if(again){
    const state=at(1758,1,13);
    check(state===((bit^edit)?3690:1188));
    note(1758,1,13,[0,1,2,3,4,5,6,7,8,9,10,11,12],"Resume","The writer returns in state "+state,
      "A common 290-tick program turns the stored difference into one of two writer phases. The next raw group is independent of the earlier bit.","Writer state");
    for(let i=0;i<=w.length;i++){
      const t=1758+20*i,raw=at(t+4,0,3),phase=raw>>2,input=raw&1;
      check((raw&2)===0&&input===Number((w+"1")[i]));
      const out=!input?"":phase?"0001":"11";
      const tick=t+20;
      check(!out||(out==="11"?at(tick,3,2)===3:at(tick,0,4)===8));
      records.push({tick,input,phase,out});
      note(t+4,0,3,[0,2],"Read "+(i+1),i===w.length?"Read the sentinel":"Next group · "+input,
        "Site 0 supplies the next input. Site 2 selects the behavior of a populated slot. The two bits are available together.","Input · phase");
      if(out==="11"){expected=tick+1;break;}
    }
    const last=records.at(-1);
    note(last.tick,last.out==="11"?3:0,last.out.length,[...last.out].map((_,i)=>i),"Issue","Generated "+last.out,
      last.out==="11"?"This is the first marked issue. Watch the very next tick.":"The slot writes 0001. The unmarked source recycles these words.","Issue");
  }else{
    if(!(bit^edit))expected=1725;
    note(1724,0,1,[0],"Return","Check the stationary column",
      "The stored difference has reached the original station. A low alone is common during operation. Look at the next sample too.","Site 0");
  }
  check(alarm===expected);
  const compare=again?records.at(-1).tick+1:1725;
  note(compare,0,1,[0],"Clock",alarm?"First consecutive lows":"An odd high arrives",
    again?"The clock tests for a marked 11 issue, with a sentinel included.":"No sentinel here. The two outcomes are actual tape exhaustion and repeated 0001 writes.","Site 0");
  note(end,0,1,[0],"End",alarm?"Alarm at tick "+alarm:"Odd beats stay high",
    "The return handles one prepared pair of alternatives. Repeating such returns on an arbitrary queue is still open.","Clock");
  return finish(sim,{...p,flip:false},events,{span:72,siteAxis:true,canFlip:false,comparison:compare,
    recall85:{bit,w,again,edit,seen,trace,alarm,records,compare}});
}
export function recallPanel(s){
  const {bit,w,again,edit,compare}=s.recall85;
  const suffix=again?"/"+(w||"-"):"";
  const pick=(v,l)=>`<button data-loop-input="${v}" data-loop-at="0" aria-pressed="${s.word===v}">${l}</button>`;
  const v=bit+suffix;
  const jumps=[[224,"Input"],[240,"Issue"],[1468,"Storage"],[compare,"Clock"]];
  if(again)jumps.splice(3,0,[1758,"Resume"]);
  return `<div class="choice-chart loopback-chart cadence-chart">
    <div class="row spread"><h3>Return from site 85</h3><span>${edit?"Diagnostic copy":"Ordinary orbit"}</span></div>
    <div class="row"><span>First bit</span>${pick("0"+suffix,"0")}${pick("1"+suffix,"1")}${pick(v+"/X","Flip site 85")}</div>
    <div class="row"><span>Then</span>${pick(String(bit),"Test empty")}${pick(bit+"/0000111","Resume 0000111")}${pick(bit+"/1111","Resume 1111")}</div>
    <div class="reel-record">
      <div><h3>First writer</h3><b data-recall-start></b></div>
      <div><span>Site 85 at 1468</span><b data-recall-stored></b></div>
      ${again?'<div><span>Writer state</span><b data-recall-state></b></div><div><span>New issues</span><b data-recall-issued></b></div>':""}
    </div>
    <div class="reel-record">
      <div><h3>Site 0</h3><b data-recall-bits></b></div>
      <div><span>First 00</span><b data-recall-alarm></b></div>
    </div>
    <div class="row">${jumps.map(([t,label])=>`<button data-pass="${t}">${label}</button>`).join("")}</div>
    <small>${again?"Resuming adds a sentinel. Now 00 signals the first marked 11 issue, even when the tape is still occupied.":"No sentinel. In these two runs, 00 signals an empty tag tape."} The control anticipates one pair of possible stored states.</small>
  </div>`;
}

export function displayRecall(panel,s,t){
  const {bit,again,edit,seen,trace,alarm,records}=s.recall85;
  const put=(k,v)=>panel.querySelector("[data-recall-"+k+"]").textContent=v;
  put("start",t<240?"Waiting":bit?"0001":"Vacancy");
  put("stored",t<1468?"Waiting":edit?seen+" → "+(1-seen):seen);
  if(again){
    put("state",t<1758?"Waiting":parseInt([...s.read(1758,1,13)].reverse().join(""),2));
    put("issued",records.filter(r=>r.tick<=t).map(r=>r.out||"·").slice(-4).join(" ")||"—");
  }
  put("bits",trace.slice(Math.max(0,t-13),t+1).padStart(14,"·"));
  put("alarm",alarm!==null&&alarm<=t?"Tick "+alarm:"Quiet");
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
