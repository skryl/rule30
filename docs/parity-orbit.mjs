import {strips} from "./parity-strips.mjs";

// Native measurements retain just the initial row and incoming edge
// cells. Reconstruct every interior cell by ordinary Rule 30. The left
// register edge shifts one cell west on even steps.
function reconstruct(encoded,length,moving=false){
  const data=atob(encoded),rows=new Uint8Array(320*length);
  const bit=i=>(data.charCodeAt(i>>3)>>(7-i%8))&1;
  for(let i=0;i<320;i++)rows[i]=bit(i);
  for(let t=1;t<length;t++){
    const offset=t*320,edge=320+2*(t-1),shift=Number(moving&&t%2===0);
    rows[offset]=bit(edge);
    rows[offset+(shift?1:319)]=bit(edge+1);
    for(let i=offset+1+shift;i<offset+319+shift;i++){
      const j=i-320-shift;
      rows[i]=rows[j-1]^(rows[j]|rows[j+1]);
    }
  }
  return rows;
}

export const registerSite=t=>260844-Math.floor(t/2);
export function parityOrbit(word){
  if(!/^[01]$/.test(word))throw Error("Select one input bit.");
  const data=strips[Number(word)],end=521684,cut=521358;
  const register=reconstruct(data.register,7745,true);
  const period=reconstruct(data.repeat,11);
  const finish=reconstruct(data.finish,end-cut+1);
  function cell(t,x){
    if(!Number.isInteger(t)||t<0||t>end)throw RangeError("Tick outside the measured strip.");
    const far=x>100000;
    const j=159+x-(far?registerSite(t):2);
    if(j<0||j>=320||far&&t>7744)throw RangeError("Site outside the measured strip.");
    if(far)return register[320*t+j];
    return t<cut?period[320*(t%11)+j]:finish[320*(t-cut)+j];
  }
  const read=(t,x,n)=>Array.from({length:n},(_,i)=>cell(t,x+i)).join("");
  return {cell,read,end,maxCols:156,maxRows:128};
}
