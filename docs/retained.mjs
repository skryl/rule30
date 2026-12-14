// Literal 512-tick example in Rule30/RetainDemo.lean. Positions below
// are in the right-moving frame. Every reported time comes from the row.
import {row} from "./engine.mjs";

const program=0xb299a0;
const reverse=s=>[...s].reverse().join("");
export const retainedExamples=["10000","00000","01110"];
export function retainedSeed(input="10000"){
  if(typeof input!=="string"||!/^[01]{5}$/.test(input))throw Error("Enter five bits AXYTR.");
  return row(reverse(input)+reverse(program.toString(2)),-4);
}

// Set flip='X' to invert only the low output after tick 338. The
// ordinary run has no flip. The read API supports x >= t - 36.
export function retainedReplay(input="10000",count=3,flip=""){
  if(!Number.isSafeInteger(count)||count<1)throw Error("Use a positive round count.");
  if(!["","A","X","Y"].includes(flip))throw Error("Use one of A, X, Y for the diagnostic.");
  const seed=retainedSeed(input), end=512*count;
  const words=new Uint32Array(end+1), left=new Uint32Array(end+1);
  words[0]=parseInt(reverse(seed.data),2);
  const bit=flip?1<<(4-"AXY".indexOf(flip)):0;
  for(let t=0;t<end;t++){
    const a=words[t]^(t===338?bit:0), b=left[t];
    words[t+1]=a^((a>>>1)|(a>>>2));
    left[t+1]=b^((b>>>1)|(b>>>2)|(a<<31)|(a<<30));
  }
  function cell(t,x){
    const j=x-t;
    if(t<0||t>end||j< -36)throw RangeError("Outside the retained register replay.");
    if(j< -4)return (left[t]>>>(j+36))&1;
    return j>24?0:(words[t]>>>(j+4))&1;
  }
  const read=(t,x,n)=>Array.from({length:n},(_,i)=>cell(t,x+i)).join("");
  const live=t=>reverse(read(t,t-4,5)), events=[];
  for(let t=0;t+512<=end;t++){
    if(words[t]>>>5!==program)continue;
    const start=live(t),early=live(t+94),before=live(t+108),after=live(t+240);
    const put=live(t+304),written=live(t+338),next=live(t+512);
    events.push({t,start,early,before,after,put,written,next,
      readAddress:+start[0],address:+before[1],writeAddress:+put[0]});
  }
  return {sim:{seed,end,cell,read,words,left},events};
}
