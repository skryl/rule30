// Inverse strips for the repeatable register circuits. Solve one left
// rail for the given cycle, independent of the monitored round count.
import {row} from "./engine.mjs";
import {cyclicRail} from "./duet.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const little=v=>[...v.toString(2)].reverse().join("");
const tile="011111001000",wall=(16332).toString(2).padStart(15,"0");
const turn=n=>[tile.repeat(n),"011".repeat(10*n)];
const prompt=["",little(15370989546879).padEnd(44,"0")];
const tail=[6,1,2,0,0,1,5,3,3].map(c=>"0"+"1".repeat(c)).join("");

export function repeat(p){
  const vault=p.mode==="vault";
  if(!/^\d[01](\/\d[01]){0,2}$/.test(p.word))
    throw Error("Enter 1–3 commands. Use a distance digit followed by a bit, separated by /.");
  const parts=[],program=p.word.split("/").map(s=>{
    const d=Number(s[0]),arg=Number(s[1]);
    if(vault){
      if(d>3)throw Error("Use wait digits 0–3 and a command bit. Try 01 or 21/00.");
      const k=8*d+2*(1-arg);
      for(let i=0;i<k;i++)parts.push(turn(1));
      parts.push(prompt,turn(6),...Array(5).fill(turn(1)),prompt,turn(11));
      return {d,arg,k,w:12*k+264,len:30*k+748};
    }
    if(d<5)throw Error("The first digit must be 5–9. Try 51 or 51/60.");
    parts.push([String(1-arg)+"0000"+wall.repeat(d),"011011100".repeat(4*d)+tail]);
    return {d,arg,w:15*d+5,len:36*d+30};
  });
  const runs=program.length===1?6:program.length===2?3:2;
  const seq=Array(runs).fill(program).flat();
  let time=0,base=0,a=p.state;
  const schedule=seq.map(({d,arg,w,len,k})=>{
    const value={d,arg,t:time,x:base,k,active:Boolean(arg&&a)};
    base-=w;time+=len;a=1-(a&arg);
    return value;
  });
  const target=schedule.find((v,i)=>v.active&&i>0)??schedule.find(v=>v.active);
  if(p.flip&&!target)throw Error("Choose a stage where both inputs are 1.");
  const edit=!target?undefined:vault?[target.t+30*target.k+224,target.x-12*target.k-36]:[target.t,target.x+2];
  const margin=time-base+600,rail=new Uint8Array(margin+1);
  cyclicRail(rail,parts);
  const raw=vault?0x2fb2efa90fc80073757n|(BigInt(p.state)<<46n):p.state?106:164;
  const seed=row(rail.reverse().join("")+little(raw),-margin);
  const sim=packedOrbit(seed,time,base-530,530,p.flip?new Map([edit]):undefined);
  const events=[],steps=[];
  const put=(...args)=>{
    const e=point(sim,...args);
    events.push(e);
    return e;
  };
  let comparison=0;
  schedule.forEach((v,i)=>{
    const {d,arg,t,x,k}=v,after=seq[i].len+t,delta=seq[i].w,changed=p.flip&&v===target;
    if(v===target)comparison=after;
    const h=sim.cell(t,x+(vault?47:2)),output=(1-(h&arg))^Number(changed);
    const result=sim.cell(after,x-delta+(vault?47:2));
    check(output===result);
    steps.push({t,after,h,arg,result});
    if(vault){
      const r=put(t,x+1,47,[3,35,46],i+1,"Reset pair · read H",
        `The first 42 cells reset to the same word. The next operand H = ${h} survives at site ${x+47}. After ${k} increments the high register will supply ${arg}.`,"q · r · H");
      check(parseInt([...r.raw.slice(0,42)].reverse().join(""),2)===0xfc80073757);
      check(sim.cell(t+30*k,x-12*k+36)===arg);
      const e=put(t+30*k+224,x-12*k-36,1,[0],"×","Read the stored operand",
        `The high register holds AND(${h}, ${arg}) = ${h&arg}. ${changed?"Change this one result before the next five additions.":"It will survive five more additions."}`,"AND");
      const s=put(t+30*k+374,x-12*k-96,1,[0],"+5","Keep the result",
        "After five increments the high bit again holds the product. Its complement becomes the next stored H.","After five");
      check(+e.value===(h&arg)&&+s.value===1-output);
    }else{
      const b=put(t,x,3,[0,2],i+1,"Choose the speed",
        `Command ${arg} and the previous register ${h} control the speed of ${d} blocks. ${changed?"Only this previous bit is flipped after the sample.":"Both values are physical cells."}`,"Command · bit");
      check(+b.raw[0]===1-arg);
      b.value=String(arg)+h;
      const y=x-delta+1,tick=after-30;
      const remains=sim.read(tick,y,30)===[...wall.repeat(2)].reverse().join("");
      check(remains===!result);
      const mark=put(tick,y,30,[],"D","Read the remaining blocks",
        remains?"At least two blocks remain. In 30 ticks the new register will be zero.":"All blocks are gone. In 30 ticks the new register will be one.","Blocks");
      mark.value=remains?"≥2":"0";
    }
  });
  put(time,base+(vault?47:2),1,[0],"↺","Start the next pass",
    "Only the display ends. The result is a live input to the same program on the next pass.","Result");
  return finish(sim,p,events,{span:120,canFlip:Boolean(target),edit,comparison,repeat:{vault,steps}});
}
