// Direct Rule 30 replay of Rule30/FrontBoth.lean, with no interventions.
// The gate is 'nand' (two literal inputs) or 'imp' (Y implies X).
import {row,get} from "./engine.mjs";

const drive=500431, mask=(1<<19)-1;
const tick=w=>w^((w>>>1)|(w>>>2));
const spin=w=>tick(w|(w<<19))&mask;
const reverse=s=>[...s].reverse().join("");
const bits=(w,n)=>Array.from({length:n},(_,i)=>(w>>>i)&1).join("");
const phase9=w=>{for(let t=0;t<9;t++)w=spin(w);return w};
export const frontExamples=["11","10","01","00"];

export function frontSeed(input="11",gate="nand"){
  if(!frontExamples.includes(input))throw Error("Enter two bits X and Y.");
  if(!["nand","imp"].includes(gate))throw Error("Choose NAND or implication.");
  const [x,y]=[...input].map(Number),g=phase9(drive);
  let w=(drive<<1)|(drive>>>18);
  for(let t=0;t<9;t++)w=tick(w);
  w=(w&~13)|(x<<3)|(y<<(gate==="imp"?2:0));
  const left=Array.from({length:19},(_,i)=>(g>>>((36-i)%19))&1).join("");
  return row(bits(w,20),-20,left,"0");
}

export function frontReplay(input="11",gate="nand",count=4){
  if(!Number.isSafeInteger(count)||count<1||count>32)throw Error("Choose 1 to 32 copies.");
  const seed=frontSeed(input,gate),end=1990+390*(count-1);
  const stride=Math.ceil((2*end+96)/32),width=32*stride;
  const rows=new Uint32Array((end+1)*stride), depth=new Int32Array(end+1);
  const ground=new Uint32Array(end+1);
  ground[0]=phase9(drive);
  for(let i=0;i<width;i++)rows[i>>>5]|=get(seed,i-width)<<(i&31);
  function cell(t,p){
    const i=p-t+width;
    if(t<0||t>end||i<0)throw RangeError("Outside the front replay.");
    return i>=width?0:(rows[t*stride+(i>>>5)]>>>(i&31))&1;
  }
  const read=(t,p,n)=>Array.from({length:n},(_,i)=>cell(t,p+i)).join("");
  const stock=(t,p)=>(ground[t]>>>(((p-t)%19+19)%19))&1;
  const live=t=>reverse(read(t,t-19,4));
  const header=reverse((0x7b97).toString(2)),checkpoints=[],arrivals=[],events=[];
  let d=20,record=0,physical=0;
  for(let t=0;t<=end;t++){
    if(t){
      const base=(t-1)*stride;
      for(let a=0;a<stride;a++){
        const u=rows[base+a],v=a+1<stride?rows[base+a+1]:0;
        rows[base+stride+a]=u^((u>>>1)|(u>>>2)|(v<<31)|(v<<30));
      }
      ground[t]=spin(ground[t-1]); d+=2;
    }
    while(d>=0&&cell(t,t-d)===stock(t,t-d))d--;
    depth[t]=d;
    if(t>=1941&&(t-1941)%390===0){
      const n=(t-1941)/390,p=-513-96*n;
      checkpoints.push({n,t,p,bit:cell(t,p),background:stock(t,p),edge:t-d,fresh:record<t-p});
    }
    if(t>=1990&&(t-1990)%390===0){
      const n=(t-1990)/390,p=-522-96*n;
      arrivals.push({n,t,p,bit:cell(t,p),background:stock(t,p),edge:t-d,fresh:physical< -p});
    }
    record=Math.max(record,d);
    physical=Math.max(physical,d-t);
  }
  for(let t=0;t+256<=end;t++){
    if(read(t,t-15,15)!==header)continue;
    const start=live(t),early=live(t+104),before=live(t+113),after=live(t+139);
    const put=live(t+214),written=live(t+244),next=live(t+256);
    events.push({t,start,early,before,after,put,written,next,
      readAddress:+start[0],address:+before[1],writeAddress:+put[0],
      changed:before[1]==="0"?"Y":"T"});
  }
  return {sim:{seed,end,cell,read,stock,depth,ground,rows,stride},checkpoints,arrivals,events};
}
