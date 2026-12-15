// The eight-label Return program. See DOUBLE_RELAY_RETURN.md. All samples
// below, including edited configurations, come from cells of one orbit.
import {row,evolve} from "./engine.mjs";

export const returnMax=6;
const capacity=returnMax,lane=70+1024*capacity,limit=64+512*capacity;
const base=0x75e4d9e6d784f1n,upper=0xebc9b;
const little=(n,w)=>[...n.toString(2).padStart(w,"0")].reverse().join("");
const basis=little(base,55);
const banks=new Map();

function west(y){
  if(banks.has(y))return banks.get(y);
  // All temporal columns of the common controller, then one suffix
  // XOR inverse per site from east to west. No X input or trial run.
  const ticks=512*y,width=35+1536*y;
  let near=0n,far=0n,u=upper;
  for(let i=0;i<ticks;i++){
    near|=BigInt(u&1)<<BigInt(i);
    far|=BigInt((u>>1)&1)<<BigInt(i);
    u^=(u>>1)|(u>>2);
  }
  const mask=(1n<<BigInt(ticks))-1n;
  const data=new Array(width);
  for(let d=1;d<=width;d++){
    const bit=d<=35?+basis[35-d]:1-d%2;
    let v=(near|far)|(BigInt(bit)<<BigInt(ticks));
    for(let j=1;j<=ticks;j*=2)v^=v>>BigInt(j);
    far=near;
    near=v&mask;
    data[width-d]=Number(v&1n);
  }
  const s=data.join("")+little(upper,20)+"0".repeat(ticks);
  banks.set(y,s);
  return s;
}

export function returnSeed(x,y){
  const start=-65-512*x-2048*y;
  const prefix="01".repeat(15+256*x)+west(y)+"0".repeat(512*x)+"1";
  const i=-64-512*x-start;
  const data=prefix.slice(0,i)+(1-Number(prefix[i]))+prefix.slice(i+1);
  return row(data.padEnd(lane+512*y-start,"0")+"1",start,"10");
}

// The phase thresholds depend on one fixed stock and neither input.
// Cache distances only. No rows from this reference are fed to the run.
let bounds;
function thresholds(){
  if(bounds)return bounds;
  const n=256*capacity+12;
  const stock=evolve(row(basis,-35,"10"),n,-35,n+20);
  bounds=Array.from({length:capacity+1},(_,q)=>{
    let i=0;
    while(i<256*q+53&&stock.cell(256*q+12,i-35)===(i&1))i++;
    if(i===256*q+53)throw new Error("Missing stripe threshold");
    return i;
  });
  return bounds;
}

function inspect(bit){
  const first=(predicate,n)=>{
    for(let i=0;i<=n;i++)if(predicate(i))return i;
    throw new Error("Missing counter marker");
  };
  const scan=j=>first(i=>bit(j+i),limit);
  const branch=(x,y)=>x?["second",x-1,y]:["last",0,y];
  const d=36+first(i=>bit(-36-i)!==1-i%2,limit);
  const units=n=>Math.floor(n/512);
  if(d===36){
    const a=scan(19),b=scan(lane-1);
    return a%512===1?["first",units(a),units(b)]:branch(units(a),units(b));
  }
  if(d%256===48)return ["drain",0,units(d-48+256)];
  if(d%256===63)return branch(units(d-63),0);
  if(![62,64].includes(d%256))throw new Error("Unexpected western distance");
  const at=first(i=>bit(i-35)!==(i&1),limit);
  const phase=thresholds().findIndex(k=>k>=at);
  if(phase<0)throw new Error("Unreadable transfer phase");
  const j=256*phase;
  if(bit(j+4)){
    const x=units(scan(j+20));
    if(!phase)return ["first",x,0];
    return [phase%2?"odd":"even",x,units(d-64+256)-x];
  }
  if(!bit(j+2))throw new Error("Missing increment signal");
  const x=units(scan(j+22));
  return ["bump",x,units(d-62+256)-x-1];
}

export const returnOps={
  first:"DEC X",second:"DEC Y",last:"DEC Y",bump:"INC Y",odd:"DEC X",even:"DEC X",drain:"DEC Y"
};
export function returnEdits(x,y){
  return ["none",...(x-y>=2?["transfer"]:[]),...(x>y?["drain"]:[])];
}

export function returnCounter(x,y,edit){
  if(![x,y].every(n=>Number.isInteger(n)&&n>=0&&n<=returnMax)||!returnEdits(x,y).includes(edit))
    throw new Error("Unknown Return experiment");
  const delta=x-y,split=512*y;
  const transfer=split+256,drain=split+256*delta+16;
  const flip=edit==="transfer"?[transfer,276]:edit==="drain"?[drain,-48]:null;
  // The canvas shows cells before a diagnostic edit. The decoder reads
  // the edited configuration at that tick and the actual rows thereafter.
  const flips=new Map(flip?[flip]:[]);
  const sim=evolve(returnSeed(x,y),512*x+73,-36-limit,lane+limit,flips);
  const site=9,pattern="1101",window=t=>sim.read(t,site,4);
  let end=0;
  while(end<=sim.end&&window(end)!==pattern)end++;
  if(end>sim.end)throw new Error("Missing Return alarm");
  const times=[];
  for(let i=0;i<=Math.min(x,y);i++)times.push(512*i,512*i+1);
  if(delta>0){
    const span=edit==="transfer"?1:delta;
    for(let q=0;q<=span;q++){
      const t=split+256*q;
      if(q)times.push(t);
      if(q%2===0&&q<span)times.push(t+2);
    }
    const p=edit==="drain"?0:2*delta-span;
    for(let i=0;i<=Math.ceil(p/2);i++)
      times.push(split+256*span+16+256*Math.min(2*i,p));
  }
  const records=times.map(t=>{
    const [pc,x,y]=inspect(j=>sim.cell(t,j)^Number(flips.get(t)===j));
    return {t,pc,x,y};
  });
  const marks=new Map();
  if(delta>=2)marks.set(transfer,276);
  for(const r of records)if(r.pc==="drain")marks.set(r.t,-48);
  const turn=flip?.[0]??(delta>=2?transfer:delta===1?drain:times.at(-1));
  return {...sim,mode:"return",x,y,edit,site,pattern,window,hits:[end],end,turn,records,
    transfer,drain,marks,flip,checkpoints:[...times,end],pauseAtSamples:320,
    center:t=>marks.get(t)??10,
    regions:t=>[...(marks.has(t)?[[marks.get(t),1,"pulse"]]:[]),[site,4,"data"]]};
}
