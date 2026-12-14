import {get} from "./engine.mjs";

// A right-moving ray depends only on itself and rays farther right. For a
// blank right tail the last chunk supplies permanent zeros. Store one out
// of 64 frames. This avoids a quadratic cone even for 300,000-tick runs.
export function rayOrbit(seed,end,flips,start=-512) {
  const words=Math.ceil((64-start)/32), stride=64, data=new Uint32Array(words);
  if(seed.right!=="0"||seed.start+seed.data.length>start+32*words)throw Error("Expected a blank right tail.");
  for(let i=0;i<32*words;i++)data[i>>>5]|=get(seed,start+i)<<(i&31);
  const saved=new Uint32Array(words*(1+Math.floor(end/stride)));
  let t=0;
  const advance=until=>{
    for(;t<until;t++){
      const flip=flips?.get(t);
      if(flip!==undefined){
        const i=flip-t-start;
        if(i<0||i>=32*words)throw Error("Edit outside the moving strip.");
        data[i>>>5]^=1<<(i&31);
      }
      for(let i=0;i<words;i++){
        const a=data[i],b=data[i+1]??0;
        data[i]=a^((a>>>1)|(b<<31)|(a>>>2)|(b<<30));
      }
    }
  };
  for(let u=0;u<=end;u+=stride){advance(u);saved.set(data,words*(u/stride));}
  const cell=(u,x)=>{
    const i=x-u-start;
    if(i<0||u<0||u>end)throw Error("Cell outside the moving strip.");
    if(i>=32*words)return 0;
    const base=u-u%stride;
    if(t>u||t<base){
      const j=words*(base/stride);
      data.set(saved.subarray(j,j+words));t=base;
    }
    advance(u);
    return (data[i>>>5]>>>(i&31))&1;
  };
  const read=(t,x,n)=>Array.from({length:n},(_,k)=>cell(t,x+k)).join("");
  return {cell,read,seed,end,flips};
}
