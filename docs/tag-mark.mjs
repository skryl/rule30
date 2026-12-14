// The two examples use the three-entry pilot with appendants 10, 01
// and empty. Both start with two zeros. A possible one occurs only at
// the marked empty appendant, so every pop ends on its first clearance.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

function install(tape){
  let n=12,next=10;
  for(const b of [...tape].reverse()){
    n=16*n+next+2*Number(b);
    next=b==="0"?12:6;
  }
  const ticks=32*(n+1)+1;
  // Keep the closed moving suffix from −512 and a whole period at
  // 7..149. Copy its first ten bits above 149 before every update.
  const tail=[...0x67ed771fce0944681cc7dbab09da122a6792n.toString(2).padStart(143,"0")].reverse();
  const words=new Uint32Array(21);
  for(const [i,b] of [..."1010000",...tail].entries())words[16+(i>>>5)]|=Number(b)<<(i&31);
  for(let t=0;t<ticks;t++){
    words[20]=(words[20]&0x3fffff)|(words[16]>>>7)<<22;
    for(let i=0;i<=20;i++){
      const a=words[i],b=words[i+1]??0;
      words[i]=a^((a>>>1)|(b<<31)|(a>>>2)|(b<<30));
    }
  }
  const bits=Array.from({length:662},(_,i)=>(words[i>>>5]>>>(i&31))&1).join("");
  return row(bits,-512,"0",bits.slice(-143));
}

const taps=[9,25,36,43];
function pop(sim,t){
  const j=taps.findIndex(d=>sim.cell(t,t-d));
  check(j>=0&&j<3);
  const d=taps[j+1],goal="0".repeat(d-3)+"1";
  for(let u=t+32;u<=sim.end;u+=32)if(sim.read(u,u+1-d,d-2)===goal)return u;
  throw Error("No first clearance in the sample.");
}
export function tagmark(p){
  if(!/^00[01]$/.test(p.word))throw Error("Enter 001 or 000.");
  const sim=packedOrbit(install(p.word),43000,-140,43300);
  const events=[],launches=[],stages=[];
  function pointAt(t,id,title,info){
    events.push(point(sim,t,t+70,50,[49],id,title,info,"Line 119"));
  }
  let t=0;
  for(;;){
    const triple=sim.read(t,t+70,3),active=sim.cell(t,t+119);
    const empty=sim.cell(t,t+2),zero=sim.cell(t,t+15),one=sim.cell(t,t+142);
    check(empty+zero+one===1);
    const head=empty?"empty":String(one),i=launches.length;
    const title=empty?"End of the tape":active?"A valid mark":"Phase "+i+" reads "+head;
    check(head===(p.word[i]??"empty")&&active===Number(i===2&&one===1));
    pointAt(t,"L"+i,title,"The three cells at offsets 70 to 72 show "+triple+". "+
      (empty?"The observer has reached an empty tape.":
      active?"The observer has recognized a launch. Only now does the high line count as a marked instruction.":
      "The mark is low at this launch. The observer now searches the lower part of the row for the next clearance."));
    launches.push({t,triple,head,active});
    if(empty)break;
    const u=pop(sim,t);
    stages.push({t,after:u,tag:"Phase "+i,reads:[[t,"Head "+head+" · "+triple]],result:active?"Marked":"Zero"});
    if(t===0){
      check(u>32&&sim.cell(32,151));
      pointAt(32,"Early","A high line between launches",
        "Site 151 is already one in both runs. No instruction starts here. Reading this line continuously would give a false alarm.");
    }
    if(t<4704&&4704<u){
      check(sim.cell(4704,4823));
      pointAt(4704,"High","The same one appears on tape 000",
        "Site 4,823 is high in both runs. On this tape the third instruction already started at tick 1,632. This is an intermediate row.");
    }
    t=u;
  }
  return finish(sim,p,events,{span:108,center:t=>t+96,tagmark:{launches},
    schedule:["Which readings count?",stages,
      "The tiles summarize the step ending at each return. Every tick uses Rule 30. The observer checks the earlier instruction and searches a moving band for a clearance."]});
}
