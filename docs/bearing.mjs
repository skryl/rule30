import {compassSeed} from "./compass.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const stock=863665196630573900275863889223n;
const background=j=>Number(stock>>BigInt((95+j)%101)&1n);
export function bearing(p){
  const f=p.word.match(/^([0-9]|1[0-9]|2[0-9]|30)\/([01]{1,6})$/);
  if(!f)throw Error("Enter a starting count 0–30 and up to six binary commands. Try 12/1101.");
  const initial=+f[1],ops=f[2],seed=compassSeed(ops,initial);
  const q=Math.floor((initial-3)/9),threshold=9*q+3,probe=q<0?null:2020*q+670;
  const rounds=Math.max(ops.length,Math.ceil((probe??0)/820));
  const sim=packedOrbit(seed,rounds*820,-120*rounds-550,202*(initial+rounds)+630);
  let count=initial;
  const events=[],visits=[];
  for(let i=0;i<=rounds;i++){
    const t=820*i,x=-120*i;
    let d=0;
    while(d<=202*(initial+rounds)+5&&sim.cell(t,x+d)===background(d))d++;
    const measured=d===3?0:(d+2)/202;
    const op=1-sim.cell(t,x-1),zero=sim.cell(t,x+3);
    check(measured===count&&op===+(ops[i]??0)&&zero===Number(count===0));
    const next=op?zero:count+1-zero;
    visits.push({t,x,count,op,site:x+d,next});
    const action=op?zero?"Begin at one":"Reset to zero":zero?"Hold at zero":"Add one";
    const e=point(sim,t,x+d,1,[0],i,i===rounds?"Read the final count":action,
      `The first change from the repeating background is at site ${x+d}. ${zero?"It marks zero.":(d+2)+" ÷ 202 = "+measured+"."} ${i===rounds?"The counter can take another command.":"Command "+op+" sends "+count+" to "+next+"."}`,"Count");
    e.value=String(measured);events.push(e);
    count=next;
  }
  if(probe!==null){
    const bit=+(initial>threshold);
    check(sim.read(probe,probe-1,3)===ops[0]+"0"+bit);
    check(sim.cell(probe+1,probe)===(+ops[0]^bit));
    events.push(point(sim,probe,probe-1,3,[0,1,2],"Old","Read the old count",
      `The original command ${ops[0]} is on the left. A zero separates it from the test “initial count above ${threshold}”. The test gives ${bit}.`,"Three cells"),
      point(sim,probe+1,probe,1,[0],"XOR","The old count affects a new bit",
        "With the center zero, Rule 30 computes XOR of the outer bits. This read works even as new commands run. In the separate XOR counter example a new receiver uses this bit.","XOR"));
    events.sort((a,b)=>a.tick-b.tick);
  }
  return finish(sim,p,events,{span:114,visitsCompass:visits,probe,threshold,ops});
}
