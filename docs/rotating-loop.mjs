// The perpetual two-bank orbit of Rule30/RotatingGrowth.lean.
// A clock word detects both instruction streams. No observations drive updates.
import {row} from "./engine.mjs";

export const rotatingDriver = "1111001101000101111";
export const rotatingExamples = ["00110","11000","10000"];
const reverse = s => [...s].reverse().join("");
export function rotatingSeed(input="00110") {
  if(typeof input!=="string" || !/^[01]{5}$/.test(input))
    throw Error("Enter five bits for mode, address, low, high and target.");
  return row(reverse(input)+"111",-4,"0",rotatingDriver);
}

// A 19-site ring on the right, the eight register cells, and 32 extra
// left cells for drawing. Valid at every physical site x >= tick - 36.
export function rotatingOrbit(input,end,diagnostic=false) {
  const seed=rotatingSeed(input);
  const words=new Uint32Array(end+1), left=new Uint32Array(end+1);
  words[0]=parseInt(reverse(seed.data+seed.right),2);
  for(let t=0;t<end;t++){
    // Optional single change after sampling. The address test inverts
    // site 79 at tick 80. The low test inverts site 4563 at tick 4565.
    const flipAddress=(diagnostic===true||diagnostic==="address")&&t===80;
    const flipLow=diagnostic==="low"&&t===4565;
    const flipMiddle=diagnostic==="middle"&&t===1755;
    const a=words[t]^(flipAddress?8:flipLow?4:flipMiddle?16:0), b=left[t];
    const wrap=a|(((a>>>8)&3)<<27);
    words[t+1]=(a^((wrap>>>1)|(wrap>>>2)))&0x7ffffff;
    left[t+1]=b^((b>>>1)|(b>>>2)|(a<<31)|(a<<30));
  }
  function cell(t,x){
    const j=x-t;
    if(t<0 || t>end || j< -36)throw RangeError("Outside the rotating replay.");
    if(j< -4)return (left[t]>>>(j+36))&1;
    const bit=j<=3?j+4:8+(j-4)%19;
    return (words[t]>>>bit)&1;
  }
  const read=(t,x,length)=>Array.from({length},(_,i)=>cell(t,x+i)).join("");
  return {seed,end,cell,read,words,left};
}

// Associate each upper-bank write with the lower-bank clock 4,405 ticks
// later. The hold/step choice and both data writes are read from the orbit.
export function rotatingReplay(input="00110",count=4,diagnostic=false){
  if(!Number.isSafeInteger(count)||count<1)throw Error("Use a positive round count.");
  const end=4565+3705*(count-1), sim=rotatingOrbit(input,end,diagnostic), events=[];
  for(let t=0;t+4565<=end;t++){
    if((sim.words[t]>>>8)!==500431)continue;
    const tx=t+80, rx=tx+4405, write=rx+80;
    if(sim.read(rx,rx+1,19)!==rotatingDriver)throw Error("Missing receiver clock.");
    const from=reverse(sim.read(t,t-1,5)), upper=reverse(sim.read(tx,tx-1,5));
    const before=reverse(sim.read(rx,rx-4,5)), after=reverse(sim.read(write,write-4,5));
    const sent=+upper[4], address=+before[1], data=+before[2+address];
    events.push({t,tx,rx,write,from,upper,sent,before,address,data,after});
  }
  return {sim,events};
}

// Read the two selective writes linked by a data bit. The isolated
// diagnostic inverts the middle address after sampling tick 1,755.
export function rotatingRoute(input="00110",count=4,diagnostic=false){
  if(!Number.isSafeInteger(count)||count<1)throw Error("Use a positive round count.");
  const end=8270+3705*(count-1), sim=rotatingOrbit(input,end,diagnostic?"middle":false);
  const sample=(t,j)=>reverse(sim.read(t,t+j-4,5)), events=[];
  for(let t=0;t+6515<=end;t++){
    if(((sim.words[t]>>>6)&0x7ffff)!==500431)continue;
    const before=sample(t,1), changed=Boolean(diagnostic && t===1755);
    const address=+before[1]^Number(changed), after=sample(t+80,1);
    const rx=t+6435, next=sample(rx,0), out=sample(rx+80,0);
    if(sim.read(rx,rx+1,19)!==rotatingDriver)throw Error("Missing read clock.");
    const sent=+after[2], data=+next[2+sent];
    events.push({t,before,changed,address,tx:t+80,after,sent,rx,next,data,write:rx+80,out});
  }
  return {sim,events};
}
