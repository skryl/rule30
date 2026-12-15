// The 21-label transfer machine in DOUBLE_RELAY_FOLD.md.
// A sparse set of packed rows lets the viewer seek to any ordinary tick.
import {row} from "./engine.mjs";
import {armBank,left,word,measureClock} from "./two-counter-beat.mjs";

export const foldMax=9;
const table={
  first:["decY","second","keep3"],
  second:["decY","third","add2"],
  third:["decY","fourth","add1"],
  fourth:["decY","save","keep"],
  save:["incX","first"],
  keep3:["decY","keep2","keep2"],
  keep2:["decY","keep1","keep1"],
  keep1:["decY","keep","keep"],
  keep:["decY","scan","scan"],
  add2:["decY","add1","add1"],
  add1:["decY","add","add"],
  add:["incY","scan"],
  scan:["decX","plus","judge"],
  plus:["incY","twice"],
  twice:["incY","test"],
  test:["decX","restore","again"],
  restore:["incX","scan"],
  again:["decX","first","first"],
  judge:["decY","halt","spin"],
  halt:["halt"],
  spin:["decY","spin","spin"],
};
const labels={decX:"DEC X",decY:"DEC Y",incX:"INC X",incY:"INC Y",halt:"HALT"};
export const foldOps=Object.fromEntries(Object.entries(table).map(([pc,[op]])=>[pc,labels[op]]));
const step=a=>a^((a>>1n)|(a>>2n));
const bit=(v,i)=>Number((v>>BigInt(i))&1n);
const pack=s=>BigInt("0b"+[...s].reverse().join(""));

// The only prepared amounts are the upper block sizes. The live initial
// low digit is appended separately and no later remainder is supplied.
function tape(x,y){
  let upper=y>>1;
  const ds=[];
  for(;;){
    const n=upper>>1,b=upper&1;
    for(let i=0;i<n;i++)ds.push(0,0,0,0,0);
    ds.push(0,0,0,2*b,0);
    upper=x+n;
    if(!upper)return [...ds,0,0];
    for(let i=0;i<upper;i++)ds.push(0,0,0,2,2);
    x=0;
  }
}

export function foldEdits(x,y){
  const ds=tape(x,y),edits=[];
  for(let k=4;k<ds.length;k+=5)if(!ds[k]&&ds[k+5]!==0)edits.push("w"+edits.length);
  return ["none",...edits];
}

function during(pc,x,y,i){
  for(let k=0;k<i;k++){
    const [op,yes,no]=table[pc];
    if(op==="incX"){x++;pc=yes;}
    if(op==="incY"){y++;pc=yes;}
    if(op==="decX"){pc=x?yes:no;x=Math.max(x-1,0);}
    if(op==="decY"){pc=y?yes:no;y=Math.max(y-1,0);}
  }
  return {pc,x,y};
}

// Start from the remaining bank in this row. Unpack its staggered
// 22-site openings, then read the record boundaries from east to west
// in reverse instruction order. Neither previous state nor input needed.
function unpack(a,remaining){
  const ds=[];
  for(let k=remaining-1;k>=0;k--){
    const front=Number((a>>BigInt(22*k))&0xffffffn);
    const d=2*((front>>4)&1)+((front>>9)&1);
    if((front&0x3fffff)!==word(d)||!(front>>23))throw new Error("Missing fold guard");
    ds.push(d);
    for(let j=0;j<13;j++)a=step(a);
  }
  return ds;
}

function decode(a,remaining,q){
  if(!remaining)return {pc:q?"halt":"spin",x:0,y:0};
  const i=(2-remaining%5+5)%5,ds=[...Array(i).fill(0),...unpack(a,remaining)];
  let n=0,r=0,size=0,b=0;
  for(let j=ds.length-3;j>=4;j-=5){
    if(ds[j]===2){
      if(n)size=2*(n-1)+b;
      n=0;r++;b=0;
    }else{
      if(!n){size=r;b=Number(ds[j-1]===2);}
      n++;r=0;
    }
  }
  return n?during("first",size-(n-1),4*(n-1)+2*b+q,i)
          :during("scan",r,2*(size-r)+(q^Number(i===4)),i);
}

// Fixed input fields X and Y have two bits each. Three upper bits of
// 4X+Y are placed on successive physical slots. Capacity is independent
// of the operands. Only active five-step groups advance the source.
export const fixedEdits=["none","w0","w1","w2"];
function slots(){
  let start=0;
  return [3,1,0].map(cap=>{
    const s={start,cap,k:start+5*cap+3};
    start+=10*cap+5;
    return s;
  });
}
function schedule(x,y){
  const input=4*x+y,ds=[];
  for(const [i,{cap}] of slots().entries()){
    for(let j=0;j<cap;j++)ds.push(0,0,0,0,0);
    ds.push(0,0,0,2*((input>>(i+1))&1),0);
    for(let j=0;j<cap;j++)ds.push(0,0,0,2,2);
  }
  return [...ds,0,0];
}

// Reconstruct the active group at its opening from the unconsumed
// commands. The first split places just the two lowest bits in Y.
function fixedGroup(bank,n,q,k,slot,fields){
  const suffix=unpack(bank,n);
  const upper=fields.filter(s=>s.k>slot.k).map(s=>suffix[s.k-k]>>1);
  const a=upper.reduceRight((v,b)=>2*v+b,0);
  const i=(k-slot.start)/5;
  let state;
  if(i<=slot.cap){
    const j=slot.start===0?0:a;
    if(i<j||i===slot.cap){
      const h=i===slot.cap?0:j-i;
      state={pc:"first",x:a-h,y:4*h+suffix[slot.k-k]+q};
    }
  }else{
    const j=i-slot.cap-1;
    if(j<a)state={pc:"scan",x:a-j,y:2*j+q};
  }
  return {state,amount:a};
}

// Bits are packed in increasing site order with a moving origin. The
// eastern half-line is all zero, so the right shift is exact there too.
// One measurement per tick, including the actual gate on arrival.
// At the first a1b001 the next tick opens a gate nine cells west.
// A high on the first sample after a gate confirms the terminal key.
function listener(start){
  let site=start,window="",gate=true,done=false,last=null;
  return (raw,lo)=>{
    if(done)return null;
    const j=gate?site:site-11,b=bit(raw,j-lo);
    if(gate){
      gate=false;
      window="";
      return {j,b,gate:true,last,window};
    }
    if(!window&&b)done=true;
    window=(window+b).slice(-6);
    const hit=/^.1.001$/.test(window);
    if(hit){
      const a=+window[0],c=+window[2];
      last=2*(a^c)+1-c;
      gate=true;
      site-=9;
    }
    return {j,b,window,hit,last,done};
  };
}

export function foldCounter(x,y,edit="none",fixed=false){
  if(![x,y].every(n=>Number.isInteger(n)&&n>=0&&n<=(fixed?3:foldMax))||
    !(fixed?fixedEdits:foldEdits(x,y)).includes(edit))throw new Error("Invalid fold input");
  const ds=fixed?schedule(x,y):tape(x,y),T=13*ds.length;
  const key=10+8*T-11*Math.floor((2*T+2)/3),end=T+54+26*key;
  const pin=29+13*key,station=pin+9*ds.length;
  const seed=row(armBank(ds,T,pin).join("")+(y&1)+"1",9,left);
  if(seed.data.length!==station-7)throw new Error("Misplaced fold input");
  const origin=-end-400;
  const prefix=[...left.repeat(Math.ceil((9-origin)/left.length)).slice(0,9-origin)].reverse().join("");
  let raw=pack(prefix+seed.data),spatial=null,source;
  const records=[],writes=[],edits={},column=[],flips=new Map(),chunks=[];
  const chunk=64,fields=slots();
  let active=true,field,group,input,incoming,opening,k=-1;
  const serial=[],listen=listener(seed.start+seed.data.length-2);
  // Diagnostic flips apply after the displayed row and before its successor.
  const advance=(a,t)=>step(flips.has(t)?a^(1n<<BigInt(flips.get(t)-origin-t)):a);
  for(let t=0;t<=end;t++){
    if(t%chunk===0)chunks.push(raw);
    const lo=origin+t;
    const sample=listen(raw,lo);
    if(sample)serial.push(sample);
    if(sample?.gate){
      opening=t;
      k++;
      const site=sample.j,n=(site-pin)/9;
      if(n<0||!Number.isInteger(n))throw new Error("Misaligned serial opening");
      const bank=(raw>>BigInt(site-22*n-lo))&((1n<<BigInt(22*n+2))-1n);
      const q=sample.b;
      source=null;
      if(!fixed||n===0)source={t,site,...decode(bank,n,q)};
      else if(n<=2)source={t,site,pc:n===2?"scan":"judge",x:0,y:q};
      else{
        if(k%5===0){
          field=fields.find(s=>k>=s.start&&k<s.start+10*s.cap+5);
          group=fixedGroup(bank,n,q,k,field,fields);
        }
        if(active&&group.state){
          const {pc,x,y}=group.state;
          source={t,site,...during(pc,x,y,k%5)};
        }
        if(k===field.k){input=bit(raw,site-18-lo);incoming=q;}
      }
      if(source)records.push(source);
    }
    if(sample&&!sample.done&&t-opening===11&&(fixed?k===field.k+1:["keep","add"].includes(source.pc))){
      const j=station-9*k-7,name="w"+writes.length,sign=bit(raw,j-lo);
      if(edit===name)flips.set(t,j);
      edits[name]=[t,j];
      const w={t,j,name,sign,sent:sign^Number(edit===name)};
      if(fixed){
        Object.assign(w,{input,incoming,active,site:j-2,open:t-24,returnTick:t+2});
        if((input^incoming)!==sign)throw new Error("Incorrect fixed-slot write");
        if(!group.amount)active=false;
      }
      writes.push(w);
    }
    const three=Number((raw>>BigInt(1-lo))&7n);
    column.push((three>>1)&1);
    if(spatial===null&&!three)spatial=t;
    raw=advance(raw,t);
  }
  if(k!==ds.length||!serial.at(-1).done||serial.length!==T+2)throw new Error("Incomplete serial trace");
  const clock=measureClock(column.join(""),spatial);
  const flip=edits[edit];
  let cached=-1,rows;
  function at(t){
    const k=Math.floor(t/chunk);
    if(k!==cached){cached=k;rows=[chunks[k]];}
    while(rows.length<=t%chunk)rows.push(advance(rows.at(-1),k*chunk+rows.length-1));
    return rows[t%chunk];
  }
  // Cache just the visible strip. Rendering a long run must not unpack
  // the entire cone once per screen pixel.
  const visible=new Map();
  function cell(t,j){
    let v=visible.get(t);
    if(!v||j<v.lo||j>=v.lo+v.data.length){
      if(visible.size>512)visible.clear();
      const lo=Math.max(origin+t,j-320);
      const bits=(at(t)>>BigInt(lo-origin-t))&((1n<<640n)-1n);
      v={lo,data:[...bits.toString(2).padStart(640,"0")].reverse()};
      visible.set(t,v);
    }
    return +(v.data[j-v.lo]??0);
  }
  const read=(t,j,n)=>Array.from({length:n},(_,i)=>cell(t,j+i)).join("");
  const checkpoints=[...new Set([...records.map(r=>r.t),...writes.flatMap(w=>fixed?[w.open,w.t,w.returnTick]:[w.t]),end-11,end-1,end])].sort((a,b)=>a-b);
  const center=t=>t>T?2:station-9*Math.floor(t/13)-Math.min(9,Math.floor(9*(t%13)/13));
  const writing=new Map(writes.map(w=>[w.t,w.j]));
  if(fixed)for(const w of writes){
    if(cell(w.returnTick,w.site)!==w.sent)throw new Error("Fixed write missed the input site");
    writing.set(w.open,w.site);
    writing.set(w.returnTick,w.site);
  }
  return {...clock,serial,seed,end,cell,read,origin,flips,records,writes,edits,flip,edit,x,y,T,station,pin,
    mode:fixed?"fixed":"fold",turn:writes[0].t,checkpoints,center,
    regions:t=>[...(writing.has(t)?[[writing.get(t),1,"pulse"]]:[]),[serial[t]?.j??2,1,"data"]]};
}
