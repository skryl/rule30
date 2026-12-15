// Exact closed suffix shared by Ring and Bell. In moving coordinates each
// update reads itself and the two cells to its right. Sites 7..149 form
// a full period. The lower boundary can never influence a retained cell.
import {row} from "./engine.mjs";

export function pilotOrbit(strobe,end){
  const tail=[...0x67ed771fce0944681cc7dbab09da122a6792n.toString(2).padStart(143,"0")].reverse();
  const words=new Uint32Array(21),stride=512,saved=[];
  for(const [i,b] of [..."1010000",...tail].entries())words[16+(i>>>5)]|=Number(b)<<(i&31);
  let current=-(32*strobe+1);
  function move(t){
    while(current<t){
      // Copy rays 7..16 to the unused high bits of the last word.
      words[20]=(words[20]&0x3fffff)|(words[16]>>>7)<<22;
      for(let i=0;i<20;i++){
        const a=words[i],b=words[i+1];
        words[i]=a^((a>>>1)|(b<<31)|(a>>>2)|(b<<30));
      }
      words[20]^=(words[20]>>>1)|(words[20]>>>2);
      current++;
    }
  }
  move(0);
  const bits=Array.from({length:662},(_,i)=>(words[i>>>5]>>>(i&31))&1).join("");
  const seed=row(bits,-512,"0",bits.slice(-143));
  for(let t=0;t<=end;t+=stride){
    move(t);
    saved.push(words.slice());
  }
  function cell(t,x){
    const r=x-t;
    if(r< -512||t<0||t>end)throw Error("Outside the moving strip.");
    if(t!==current){
      const block=Math.floor(t/stride);
      if(t<current||current<block*stride){
        words.set(saved[block]);
        current=block*stride;
      }
      move(t);
    }
    const i=512+(r<150?r:7+(r-7)%143);
    return (words[i>>>5]>>>(i&31))&1;
  }
  function read(t,x,n){
    let s="";
    for(let i=0;i<n;i++)s+=cell(t,x+i);
    return s;
  }
  return {seed,end,cell,read};
}
