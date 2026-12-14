// Rule30/FreshDemo.lean. One fixed interface, identical to Fresh.network.
// Positions passed to cell/read are absolute. The optional diagnostic
// suppresses only the first new low bit, immediately after sampling tick 9.
import {row,evolve} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";

const reverse=s=>[...s].reverse().join("");
const driver=(500431).toString(2);
export function freshSeed(){return row("0",0,driver,"0");}

export function freshReplay(count=3,suppress=false){
  if(!Number.isSafeInteger(count)||count<1||count>12)throw Error("Use 1 to 12 rounds.");
  const end=168+256*count, seed=freshSeed();
  const sim=packedOrbit(seed,end,-540,end+540,suppress?new Map([[9,-8]]):undefined);
  const stock=evolve(row("",0,driver,reverse(driver)),10,-40,20);
  const bits=(s,t,j)=>s.read(t,t+j,2);
  const introduction={
    t:9,x:-8,j:-17,
    before:bits(sim,8,-17),normalBefore:bits(stock,8,-17),
    carry:bits(sim,8,-15),normalCarry:bits(stock,8,-15),
    after:bits(sim,9,-17),normalAfter:bits(stock,9,-17),
    word:Array.from({length:9},(_,i)=>parseInt(bits(sim,i+1,-2*i-1),2)).join(""),
    suppress
  };
  const live=t=>reverse(sim.read(t,t-19,4)), events=[];
  const header=reverse((0x7b97).toString(2));
  for(let t=0;t+256<=end;t++){
    if(sim.read(t,t-15,15)!==header)continue;
    const start=live(t),early=live(t+104),before=live(t+113),after=live(t+139);
    const put=live(t+214),written=live(t+244),next=live(t+256);
    events.push({t,start,early,before,after,put,written,next,
      readAddress:+start[0],address:+before[1],writeAddress:+put[0],
      changed:before[1]==="0"?"Y":"T"});
  }
  return {sim,introduction,events};
}
