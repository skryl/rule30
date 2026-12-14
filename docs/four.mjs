// The dictionary supplies initial program cells. All displayed bits and
// detector matches are observations of ordinary forward Rule 30 orbits.
import {row,get} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {packedBuffer} from "./kernel.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import programs from "./four-data.mjs";

const bits=v=>v.toString(2).padStart(4,"0");
let dictionary;
export function fourSeed(key,v){
  dictionary??=programs.map(s=>atob(s));
  const [d,b,a,c]=bits(v);
  return c+a+"10"+b+d+dictionary.map(col=>(col.charCodeAt(key>>3)>>(key&7))&1).join("");
}

function step(key,v){
  const [d,b,a,c]=Array.from(bits(v),Number);
  const b0=7*d;
  const flip=i=>(key>>i)&1;
  return 8*(d^flip(14))+4*(b^flip(b0))+2*(a^flip(b0+1+b))+(c^flip(b0+3+b+2*a));
}

const taps=[5,4,1,0];

export function fourkey(p){
  if(!/^[0-7][0-9A-F]{3}$/i.test(p.word))throw Error("Enter four hexadecimal digits from 0000 to 7FFF. Try 4111.");
  const key=parseInt(p.word,16),seed=row(fourSeed(key,p.state));
  const sim=packedOrbit(seed,8192,-540,8192+610);
  const events=[],steps=[];
  let v=p.state,period;
  for(let j=0;j<=16;j++){
    const t=j*512,prev=v;
    if(j)v=step(key,v);
    const raw=sim.read(t,t,54);
    check(raw===fourSeed(key,v));
    const a=bits(prev),b=bits(v);
    const changes=[..."DBAC"].filter((_,i)=>a[i]!==b[i]).join(", ");
    if(j&&v===p.state&&!period)period=j;
    const info=j?
      (changes?"Bits "+changes+" change. ":"Every data bit stays the same. ")+
      "Both spacers and all 48 program cells have returned, shifted "+t.toLocaleString("en-US")+" sites right.":
      "From right to left, read D and B, skip two spacers, then read A and C. The 48 cells to their right hold the program.";
    const label=j?a+" → "+b:"Read the four data cells";
    events.push(point(sim,t,t,6,taps,String(j||"In"),label,info,"DBAC"));
    if(j)steps.push({tag:"Pass "+j,t:t-512,after:t,result:b,reads:[[t-512,"Input "+a],[t,"Code restored"]]});
  }
  check(16%period===0&&v===p.state);
  return finish(sim,p,events,{span:88,center:t=>t+21,four:{period,key},
    schedule:["Four bits · 512 ticks per pass",steps,
      "Choose a key from 0000 to 7FFF. The same physical code acts again after every pass. All four data bits return within 16 passes."]});
}

// The rank of (1,Y) selects a single row of the protected base orbit.
// Keep rays -ticks through 53. Nothing to their left can affect them.
const protectedTail="0110010";
function install(y){
  const ticks=512*(8*Math.floor(y/2)+6*(y%2));
  const init=row(fourSeed(0x4111,8),0,protectedTail);
  const width=ticks+54,words=Math.ceil(width/32);
  const {data,kernel}=packedBuffer(words);
  for(let i=0;i<width;i++)data[i>>>5]|=get(init,i-ticks)<<(i&31);
  if(kernel)kernel.right(data.byteOffset,width+2*ticks,words,ticks);
  else for(let t=0;t<ticks;t++)for(let i=0;i<words;i++){
    const a=data[i],b=data[i+1]??0;
    data[i]=a^((a>>>1)|(b<<31)|(a>>>2)|(b<<30));
  }
  let text="";
  for(let i=0;i<width;i++)text+=(data[i>>>5]>>>(i&31))&1;
  return row(text,-ticks,protectedTail);
}

const quiet=new Set(["0010010","0111110","0100000","0110001","0101011","1101010","0001010","1011010"]);
export function walltest(p){
  if(!/^(0|[1-9][0-9]?)$/.test(p.word)||+p.word>32)throw Error("Enter an initial Y from 0 through 32. Try 8.");
  const y=+p.word,sim=packedOrbit(install(y),4096,-560,4680);
  const events=[],steps=[];
  let first=null;
  for(let t=0;t<=4096;t++){
    const raw=sim.read(t,0,7),silent=quiet.has(raw);
    if(!silent&&first===null)first=t;
    if(t>12&&t%512!==0)continue;
    const label=t===first?"First report":silent?"Inside the silent set":"Outside the silent set";
    const note=t===first?"The seven cells have left the eight allowed words for the first time. The starting value of Y was positive.":
      t===4096?"The moving register has returned to X = 1, with Y now "+(y+2)+". The fixed observer tests the starting value, even as Y grows.":
      t===0?"These seven fixed sites will be checked on every tick. They are separate from the moving four-bit controller.":
      silent?"This pattern belongs to the eight words allowed in the zero run.":
      "This word also gives a positive reading. Only the earliest report is needed.";
    const e=point(sim,t,0,7,[0,1,2,3,4,5,6],t===first?"Hit":String(events.length),label,note,"Sites 0–6");
    if(events.length)steps.push({t:events.at(-1).tick,after:t,result:silent?"OK":"Hit",
      tag:"t "+t,reads:[[t,raw]]});
    events.push(e);
  }
  check((first===null)===(y===0));
  check(sim.read(4096,4096+6,48)===sim.seed.data.slice(-48));
  return finish(sim,p,events,{span:64,center:()=>3,wall:{y,first},
    schedule:["Fixed observer · sites 0 to 6",steps,
      "Try 0, 4, 8 and 16. The observer runs every tick. After tick 12, the tiles show selected later readings."]});
}

// The address is picked by the observer, never written into the row.
// Its position is measured on the single-cell orbit at the first visit.
export function carryscan(p){
  if(!/^([0-9]|1[0-2])$/.test(p.word))throw Error("Choose a digit from 0 to 12. Try 3 to see the carry from seven to eight.");
  const i=+p.word,n=2**i;
  const sim=packedOrbit(row("1"),3*n,-580,3*n+580);
  let d=1;
  while(d<2*n&&!sim.cell(n,n-d))d++;
  check(d<2*n);
  const delay=Math.ceil(d/2),write=n+delay,rewrite=2*n+delay;
  const events=[],steps=[];
  const mark=(t,id,label,info)=>{
    const e=point(sim,t,t-d,1,[0],id,label,info,"Raw bit");
    if(events.length)steps.push({t:events.at(-1).tick,after:t,tag:id,result:e.value,reads:[[t,"Site "+e.site]]});
    events.push(e);
  };
  mark(0,"In","Start with one live cell","Site zero is the only one. The highlighted path starts "+d+" sites to its left and moves one site right per tick.");
  mark(n,"Read","Read digit "+i+" on the first visit","The scan starts at site "+n+". Its nearest one to the left lies "+d+" sites away. The highlighted 1 encodes a logical 0.");
  if(delay>1)mark(write-1,"Near","The scan approaches","A pair moving left is about to meet the highlighted path. Every intervening raw bit was zero at launch.");
  mark(write,"Write","Change 1 to 0","The two paths meet. This 0 encodes the new logical 1. Lower digits have carried into digit "+i+"."+
    (write===2*n?" The next scan starts on this same tick.":""));
  const middle=Array.from({length:2*n-write},(_,k)=>write+k).find(t=>sim.cell(t,t-d)===1);
  if(middle!==undefined)mark(middle,"Mid","The raw bit can change","The moving path now reads 1. It must recover the written 0 by the next launch at tick "+(2*n)+".");
  if(2*n>write)mark(2*n,"Read","Read the stored 0","The carry now passes this digit and reaches farther left. The same path again holds the 0 written at tick "+write+".");
  mark(rewrite,"Write","Change 0 back to 1","The second visit writes 1 on the same moving path. A new visit to this digit starts every "+n+(n===1?" tick.":" ticks."));
  if(3*n>rewrite)mark(3*n,"Read","Return to the first value","The raw 1 has survived until the next launch. This repeated operation is a binary increment.");
  for(let t=0;t<=delay;t++){
    check(sim.cell(n+t,n+t-d)===Number(t<delay));
    check(sim.cell(2*n+t,2*n+t-d)===Number(t===delay));
  }
  check(sim.cell(3*n,3*n-d)===1);
  const regions=t=>{
    const a=[[t-d,1,"data"]];
    for(let k=n;k<=3*n;k+=n)if(t>=k&&t<k+delay)a.push([2*k-t-1,2,"pulse"]);
    if(t===0)a.push([0,1,"pulse"]);
    return a;
  };
  return finish(sim,p,events,{span:Math.max(52,2*d+18),center:t=>t-Math.floor(d/2),
    carry:{n,d,write,rewrite},regions,
    schedule:["Digit "+i+" · "+d+(d===1?" site":" sites")+" behind the source",steps,
      "Green follows one storage path. Purple traces the approaching scan. Higher digits are reached less often."]});
}
