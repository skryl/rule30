// A separate installation for the same six-slot Grove program.
// Bits are loaded according to the flag count, never the first success.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps} from "./halt.mjs";
import {groveBase} from "./halt-panels.mjs";

function install(w,n){
  const bits="0".repeat(n)+w, width=5+286*bits.length;
  let a=0n,b=0n,shift=0n;
  for(const bit of bits){
    for(const v of ["0",bit]){
      a|=(v==="1"?0x7cbn:0x7c3n)<<shift;
      b|=(v==="1"?0n:0x38n)<<shift;
      shift+=11n;
    }
  }
  // Solve for one column farther west. The terminal data after the
  // last input repeat with an eleven-tick period.
  let c=0x7c3,d=0x38;
  const top=1n<<(shift-1n),left=[],west=new Uint8Array(width);
  for(let i=0;i<width;i++){
    if(i>=5&&i<148)left.push(c&1);
    west[width-1-i]=Number(a&1n);
    const next=(a>>1n)^(a|b)^((c&1)?top:0n);
    b=a;a=next;
    const prev=((c>>1)|((c&1)<<10))^(c|d);
    d=c;c=prev;
  }
  return row(west.join("")+little(0x1aaa5a8e,35)+"0".repeat(3*w.length-1)+"1",
    1-width,left.join(""));
}

// No phase counter. Compare one column both by the first 000 and by a
// lag of eleven, and independently find every 0001 on four spatial sites.
function observe(sim){
  const bits=new Uint8Array(sim.end+1),reports=[],diffs=[];
  let first=null,broken=null,last=-1;
  for(let t=0;t<=sim.end;t++){
    bits[t]=sim.cell(t,5);
    if(first===null&&t>=2&&!(bits[t]|bits[t-1]|bits[t-2]))first=t;
    if(t>=11&&bits[t-11]!==bits[t]){
      if(!broken)broken={tick:t,old:bits[t-11],bit:bits[t]};
      diffs.push(t);
      last=t;
    }
    if(sim.read(t,0,4)==="0001")reports.push(t);
    if(first!==null&&t>=first+31)check(t-last<=20);
  }
  check(first===(broken?.tick??null)&&(!broken||broken.old===1&&broken.bit===0));
  return {column:{first,broken,bits,site:5,pattern:"000"},reports,diffs};
}

// Decode actual marked-phase reads from the six-slot source table.
// All command boundaries in this cross-check are invisible to observe().
function flags(w,n){
  const table=["100100100","010000","001000","","",""];
  let tape="100100".repeat(w.length)+[...w].map(v=>table[1+Number(v)]).join("");
  const reads=[];
  for(let j=0;j<6*(n+w.length+1);j++){
    const slot=j%6,head=tape[0];
    if(slot===5){
      const k=(j-5)/6;
      check(Number(head)===(Number(w[k-n])||0));
      if(k>=n&&k<n+w.length)reads.push({j,k,head,tape:tape.length});
    }
    tape=tape.slice(1)+(head==="1"?table[slot]:"");
  }
  return reads;
}

export function stopClock(p){
  if(!/^[01]+(?:\/\d{1,2})?$/.test(p.word))throw Error("Use 1, 2, 4, 8 or 16 flag bits, with an optional edit index.");
  const [w,choice]=p.word.split("/");
  if(![1,2,4,8,16].includes(w.length))throw Error("Use 1, 2, 4, 8 or 16 flag bits.");
  const n=groveBase(w.length),seed=install(w,n);
  const selected=choice===undefined?Math.max(0,w.indexOf("1")):Number(choice);
  if(selected>=w.length)throw Error("Choose an index from 0 through "+(w.length-1)+".");
  const edit=[22*(n+selected)+18,4],end=22*(n+w.length)+110;
  const sim=packedOrbit(seed,end,-540,540,changes(p,edit));
  const {column,reports,diffs}=observe(sim);
  const checks=flags(w,n),want=[];
  let latched=false,first=null;
  for(const [i,{head,k}] of checks.entries()){
    const time=22*k;
    checks[i].operand=sim.cell(time+14,0);
    check(checks[i].operand===Number(head));
    if(head==="1")want.push(time+15+Number(latched));
    const fires=(head==="1")!==!!(p.flip&&selected===i);
    if(fires&&!latched)first=time+19;
    latched||=fires;
  }
  check(first===column.first&&want.join()===reports.join());
  const at=(t,x,l,id,label,info,role)=>point(sim,t,x,l,taps(l),id,label,info,role);
  const events=[at(0,5,1,"In",w.length+" flag"+(w.length>1?"s":"")+" on the queue",
    "Site 5 repeats 01100100111. The tag program copies all flags through "+(1+Math.log2(w.length))+
    " generations before the test pass. Only the flag count sets the delay.","Site 5")];
  for(const [i,{head,k,j,tape}] of checks.entries()){
    const t=22*k+14;
    events.push(at(t,0,1,"#"+i,"Test flag "+i+" · command "+j,
      "The source queue has "+tape+" bits left. Its current head is "+head+". The same value appears here at site 0. "+
      (head==="1"?"A four-cell report follows.":"There is no report for this flag."),"Operand"));
    for(const r of reports)if(r===t+1||r===t+2)events.push(at(r,0,4,"Hit","A spatial report",
      "The four cells report every positive flag, even after the first. An edit later in this cycle cannot remove this earlier report.","Sites 0–3"));
    if(i===selected)events.push(at(edit[0],4,1,"Bit","One tick before the clock responds",
      (p.flip?"Invert this cell now.":"Flip this cell in a diagnostic copy.")+" The next row and every row after it match a run with this flag toggled.","Site 4"));
  }
  if(first!==null)events.push(at(first,5,1,"000","The first missing high",
    "The clock at site 5 reads 000 for the first time. Compare the last bit with its value eleven ticks earlier. No later 32-tick window can keep the old period.","Site 5"));
  if(first!==edit[0]+1)events.push(at(edit[0]+1,5,1,"Read","One tick after the selected cell",
    first!==null&&first<edit[0]?"An earlier flag has already broken the rhythm. This sample cannot undo that break.":
    "Site 5 is still high. The clock has kept its rhythm through this trial.","Site 5"));
  const endLabel=first===null?"In step forever":"The clock cannot recover";
  events.push(at(end,5,1,first===null?"Loop":"Held",endLabel,first===null?
    "The infinite-time proof keeps site 5 on its original rhythm. The tag program keeps growing its remaining queue.":
    "The stored state survives every later trial. Even with no further positive flags, every later 32-tick window contains two samples eleven ticks apart that disagree.","Site 5"));
  const r=lesson(sim,p,events,edit,"Generated flags · two local tests",
    "Sites 0–3 report each hit. Site 5 loses its old rhythm permanently after the first. A later edit cannot erase earlier samples.",
    {first:reports[0]??null,column,reports,diffs,selected,checks,compareAt:edit[0]+1});
  const regions=r.regions;
  r.center=()=>3;r.siteAxis=true;
  r.regions=t=>[[5,1,diffs.includes(t)?"data":"pulse"],...regions(t)];
  return r;
}
