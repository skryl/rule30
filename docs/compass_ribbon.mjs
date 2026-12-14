// Site 0 is the target C, site 1 the adjacent control A, and site
// d the remote control B. Memory runs from -memory.length to -1.
import {row} from "./engine.mjs";
import {stock,sequence} from "./compass_scanner.mjs";

const bed = j => stock(j-94);

export function ribbonLayout(mode="bare",size=0) {
  if(!["bare","positive","negative"].includes(mode))throw Error("Unknown launcher.");
  const bare=mode==="bare";
  if(!Number.isInteger(size)||size<0||size>(bare?4:6))throw Error("Memory too wide for this replay.");
  const long=size>(bare?0:2);
  const ticks=(bare?202:808)*(long?16:1);
  const distance=bare?(9*ticks+22)/10:57+9*((ticks-38)/10);
  return {ticks,distance};
}

export function ribbonSeed(c,a,b,mode="bare",memory="",wake="") {
  if(![c,a,b].every(v=>v===0||v===1)||!/^[01]*$/.test(memory+wake))
    throw Error("Use binary cells.");
  if(mode==="bare"&&wake)throw Error("The bare gate uses the periodic right exterior.");
  const {distance:d}=ribbonLayout(mode,memory.length);
  const mask=mode==="bare"?0:mode==="positive"?38625:75489;
  const middle=sequence(d-2,i=>{
    const j=i+2,k=j-d+18;
    return bed(j)^(k<0?0:(mask>>k)&1);
  });
  return row(memory+c+a+middle+b+wake,-memory.length,
    sequence(101,i=>bed(-memory.length-1-i)),
    sequence(101,i=>bed(d+1+wake.length+i)));
}
