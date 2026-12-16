// A nibble carries the four independent runs in its low-to-high bits
// in input order 00, 01, 10, 11. No precomputed truth tables are used.
import {contactSeed} from "./contact-seed.mjs";

export function contact(){
  const lo=-4725,hi=2352;
  let a=new Uint8Array(hi-lo+1),b=new Uint8Array(a.length);
  for(let j=0;j<a.length;j++)a[j]=(parseInt(contactSeed[j>>2],16)>>(3-j%4)&1)*15;
  a[15-lo]=12;
  a[54-lo]=10;
  let strip;
  const column=[];
  for(let t=1;t<=3531;t++){
    for(let i=t;i<a.length-t;i++)b[i]=a[i-1]^(a[i]|a[i+1]);
    [a,b]=[b,a];
    if(t===3465)strip=Array.from(a.slice(-1128-lo,-1112-lo));
    if(t>=3516)column.push(a[-1194-lo]);
  }
  return {column,strip};
}
