// The compact column installation in DOUBLE_RELAY_WATCH_COLUMN.md.
// Every diagnostic is a single-cell copy made after the indicated tick.
import {row,evolve} from "./engine.mjs";

const background=0x85ade5a420fa313a3bdf23c1cdcca43cbe7n;
const bit=i=>Number((background>>BigInt((i%143+143)%143))&1n);
export const left=Array.from({length:143},(_,i)=>bit(46-i)).join("");
const bits=(n,width)=>Array.from({length:width},(_,i)=>(n>>i)&1);
export const word=d=>1941737+16*(d>>1)+512*(d&1);

// Invert one right-moving time step using the two eastern boundary cells.
function back(target,pair){
  const a=target.slice();
  for(let i=a.length-1;i>=0;i--){
    a[i]^=Number(pair!==0);
    pair=(pair&1)*2+a[i];
  }
  return a;
}

export function armBank(digits,T,pin){
  const address=pin-17;
  let bank=Array.from({length:address-9-T},(_,i)=>bit(37+9+T+i-address));
  bank.push(...bits(9937,17));
  for(let i=digits.length-1;i>=0;i--){
    const w=word(digits[i]),edge=[];
    let u=w|(1<<23);
    for(let j=0;j<13;j++){
      edge.push(u&3);
      u^=(u>>1)|(u>>2);
    }
    for(let j=12;j>=0;j--)bank=back(bank,edge[j]);
    bank.push(...bits(w,22));
  }
  return bank;
}

function seed(x,y,width,T,pin){
  const bank=armBank(bits(x,width),T,pin);
  // Two possible PC phases. Every unary extension uses the same operation.
  let first=[...bank,0,1],second=[...bank,1,1];
  for(let i=0;i<=y;i++)[first,second]=[back(second,0),back(first,0)];
  return row(first.join(""),9,left);
}

// Decode a Y instruction from the current head, distance and bank.
// One step on rays translates to one ordinary Rule 30 tick.
function instruction(bit,t,station,width){
  let head=station+13*width+1;
  while(head>=station-32&&!bit(head+1))head--;
  const n=station-head;
  if(n>32)throw new Error("Missing Y head");
  let a=Array.from({length:22*width+2},(_,i)=>bit(head-22*width+i));
  function forward(ticks){
    for(let j=0;j<ticks;j++)a=a.map((v,i)=>v^(a[i+1]|a[i+2]));
  }
  if(n<0){for(let j=0;j< -n;j++)a=back(a,0);}else forward(n);
  const gate=a[22*width];
  const pc=n?(bit(head)?"second":"first"):a[22*width]?"test":"spin";
  let x=0;
  for(let k=0;k<width;k++){
    const offset=22*(width-k-1),d=a[offset+9];
    const observed=a.slice(offset,offset+22).reduceRight((v,b)=>2*v+b,0);
    if(observed!==word(d))throw new Error("Invalid binary tape");
    x+=d<<k;
    forward(13);
  }
  if(n<0)return {t,pc:gate&&!x?"halt":"spin",x:Math.max(0,x-gate),y:0};
  return {pc,x,y:Math.max(0,n-1),t};
}

// This inverse applies only to an ordinary halting input.
export function recoverY(t){
  const r=t%55;
  const age=r===39?3*((t-314)/55):r===17?3*((t-237)/55)+1:r===50?3*((t-160)/55)+2:0;
  if(age<14||age%2!==0)throw new Error("Not an ordinary first break");
  return age-14;
}

export function measureClock(column,spatial){
  const window=t=>t?column.slice(t-1,t+1):"·"+column[0];
  const hits=[];
  let loss=null;
  for(let t=0;t<column.length;t++){
    if(window(t)==="00")hits.push(t);
    if(loss===null&&t>=11&&column[t]!==column[t-11])loss=t;
  }
  const output=hits.length?hits[0]:null;
  if(loss!==output||(spatial===null?null:spatial+1)!==output)throw new Error("Clock mismatch");
  return {window,hits,loss,spatial,column,pattern:"00",site:2};
}

export const beatOps={first:"DEC Y",second:"DEC Y",test:"DEC X",spin:"DEC Y",halt:"HALT"};
export const beatEdits=["none","pc","sign","pin"];
export const beatMax=31;
export function beatCounter(x,y,edit){
  if(![x,y].every(n=>Number.isInteger(n)&&n>=0&&n<=beatMax)||!beatEdits.includes(edit))
    throw new Error("Invalid clock experiment");
  const width=Math.max(1,32-Math.clz32(x)),T=y+1+13*width;
  const key=10+8*T-11*Math.floor((2*T+2)/3);
  const pin=29+13*key,station=pin+9*width,end=T+54+26*key;
  const edits={pc:[y,station-1],sign:[y+12,station-7],pin:[T,pin]};
  const flip=edits[edit],flips=new Map(flip?[flip]:[]);
  const sim=evolve(seed(x,y,width,T,pin),end,-180,station+180,flips);
  const cell=(t,j)=>sim.cell(t,j)^Number(flips.get(t)===j);
  const records=[];
  for(let t=0;t<=y+1;t++)records.push(instruction(j=>cell(t,j),t,station,width));
  const enable=cell(y+1,station),terminal=cell(T,pin);
  if(edit==="none"||edit==="pc"){
    records.push(instruction(j=>cell(T+1,j),T+1,station,width));
  }
  const column=Array.from({length:end+1},(_,t)=>cell(t,2)).join("");
  let spatial=null;
  for(let t=0;t<=end;t++)if(sim.read(t,1,3)==="000"){spatial=t;break;}
  const clock=measureClock(column,spatial),loss=clock.loss;
  const marks=new Map(Object.values(edits));
  const checkpoints=[...new Set([...records.map(r=>r.t),y+12,T,T+1,end-11,end-1,end])].sort((a,b)=>a-b);
  return {...sim,x,y,edit,flip,edits,station,pin,T,enable,terminal,records,...clock,
    checkpoints,mode:"beat",turn:end-1,
    decoded:loss!==null&&edit==="none"?recoverY(loss):null,pauseAtSamples:200,
    center:t=>marks.get(t)??2,regions:t=>[...(marks.has(t)?[[marks.get(t),1,"pulse"]]:[]),[2,1,"data"]]};
}
