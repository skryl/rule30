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
function decode(a,remaining,q){
  if(!remaining)return {pc:q?"halt":"spin",x:0,y:0};
  const i=(2-remaining%5+5)%5,ds=Array(i).fill(0);
  for(let k=remaining-1;k>=0;k--){
    const front=Number((a>>BigInt(22*k))&0xffffffn);
    const d=2*((front>>4)&1)+((front>>9)&1);
    if((front&0x3fffff)!==word(d)||!(front>>23))throw new Error("Missing fold guard");
    ds.push(d);
    for(let j=0;j<13;j++)a=step(a);
  }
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

// Bits are packed in increasing site order with a moving origin. The
// eastern half-line is all zero, so the right shift is exact there too.
export function foldCounter(x,y,edit="none"){
  if(![x,y].every(n=>Number.isInteger(n)&&n>=0&&n<=foldMax)||!foldEdits(x,y).includes(edit))
    throw new Error("Invalid fold input");
  const ds=tape(x,y),T=13*ds.length;
  const key=10+8*T-11*Math.floor((2*T+2)/3),end=T+54+26*key;
  const pin=29+13*key,station=pin+9*ds.length;
  const seed=row(armBank(ds,T,pin).join("")+(y&1)+"1",9,left);
  if(seed.data.length!==station-7)throw new Error("Misplaced fold input");
  const origin=-end-400;
  const prefix=[...left.repeat(Math.ceil((9-origin)/left.length)).slice(0,9-origin)].reverse().join("");
  let raw=pack(prefix+seed.data),spatial=null,source;
  const records=[],writes=[],edits={},column=[],flips=new Map(),chunks=[];
  const chunk=64;
  // Diagnostic flips apply after the displayed row and before its successor.
  const advance=(a,t)=>step(flips.has(t)?a^(1n<<BigInt(flips.get(t)-origin-t)):a);
  for(let t=0;t<=end;t++){
    if(t%chunk===0)chunks.push(raw);
    const lo=origin+t;
    if(t<=T&&t%13===0){
      const edge=lo+raw.toString(2).length-1;
      const n=(station+1+T-edge)/13;
      if(!Number.isInteger(n)||n<0||n>ds.length)throw new Error("Unaligned fold clock");
      const site=pin+9*n;
      const bank=(raw>>BigInt(site-22*n-lo))&((1n<<BigInt(22*n+2))-1n);
      source={t,site,...decode(bank,n,bit(raw,site-lo))};
      records.push(source);
    }
    if(t<T&&t%13===11&&["keep","add"].includes(source.pc)){
      const j=source.site-7,name="w"+writes.length,sign=bit(raw,j-lo);
      if(edit===name)flips.set(t,j);
      edits[name]=[t,j];
      writes.push({t,j,name,sign,sent:sign^Number(edit===name)});
    }
    const three=Number((raw>>BigInt(1-lo))&7n);
    column.push((three>>1)&1);
    if(spatial===null&&!three)spatial=t;
    raw=advance(raw,t);
  }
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
  const checkpoints=[...new Set([...records.map(r=>r.t),...writes.map(w=>w.t),end-11,end-1,end])].sort((a,b)=>a-b);
  const center=t=>t>T?2:station-9*Math.floor(t/13)-Math.min(9,Math.floor(9*(t%13)/13));
  const writing=new Map(writes.map(w=>[w.t,w.j]));
  return {...clock,seed,end,cell,read,origin,flips,records,writes,edits,flip,edit,x,y,T,station,pin,
    mode:"fold",turn:writes[0].t,checkpoints,center,
    regions:t=>[...(writing.has(t)?[[writing.get(t),1,"pulse"]]:[]),[t<=T?center(t):2,1,"data"]]};
}
