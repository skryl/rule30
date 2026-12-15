import {accelerated,inverseScan} from "./kernel.mjs";
import {row} from "./engine.mjs";
import {A,B} from "./packet-engine.mjs";
import {opcodes,packedOrbit,MACRO,SELECTOR} from "./weighted-engine.mjs";

export const HEADER="101101111000000111000111111", GUARD=B+B;
const reverse=s=>[...s].reverse().join("");
const expand=word=>[...word].map(c=>c==="A"?A:B).join("");
const repeat=(n,f)=>Array.from({length:n},(_,i)=>f(i));

// A header, with no reference to the signs in the input, determines the
// boundary used when preparing the next command. Index 0 is the left end.
function drive() {
  const out=[];
  let data=Uint8Array.from(HEADER+GUARD,Number);
  for(let i=0;i<32;i++){
    data.set(Uint8Array.from(GUARD,Number),HEADER.length);
    for(let j=0;j<12;j++){
      out.push(data[0]+2*data[1]);
      for(let k=0;k<data.length-2;k++)data[k]^=data[k+1]|data[k+2];
    }
  }
  if(data.slice(0,27).join("")!==HEADER)throw Error("Clock failed to return");
  return out;
}
export const border=drive();
// Index each byte by the bits already restored on its right.
const undo=Uint8Array.from(repeat(1024,x=>{
  let pair=x>>8;
  for(let i=7;i>=0;i--)pair=pair*2+(((x>>i)&1)^Number(!!(pair&3)));
  return pair&255;
}));

export function preload(tick,target,edges=border) {
  const data=new Uint8Array(Math.ceil(target.length/8));
  for(let i=0;i<target.length;i++)data[i>>>3]|=Number(target.at(-i-1))<<(7-(i&7));
  if(accelerated&&edges===border&&tick%3===0&&data.length)inverseScan(data,tick,border,undo);
  else for(let t=tick-1;t>=0;t--){
    let pair=edges[t%edges.length];
    for(let j=0;j<data.length;j++){
      data[j]=undo[(pair<<8)+data[j]];
      pair=data[j]&3;
    }
  }
  return reverse(repeat(target.length,i=>(data[i>>>3]>>>(7-(i&7)))&1).join(""));
}

const flip={"+":"-","-":"+",".":"."};
function compile(word,square) {
  const normal=[...word].map(c=>MACRO[c]).join("");
  if(!square)return normal;
  const opposite=[...word].map(c=>MACRO[flip[c]]).join("");
  return [...word].map(c=>SELECTOR[c]+normal+"B"+opposite+"B"+reverse(SELECTOR[c])).join("");
}

export const limits={zero:12,square:4,countdown:4};
const names={A:"Swap 0 and 1",B:"Swap 1 and 2",M:"Merge",P:"Timed swap P",N:"Timed swap N"};

export function zeroRun(trit,mode,word,future="BP") {
  if(!Object.hasOwn(limits,mode))throw Error("Choose a count test.");
  if(!/^[+.-]+$/.test(word)||word.length>limits[mode])
    throw Error(`Use 1–${limits[mode]} signs from + − .`);
  if(!/^[ABMPN]{0,8}$/.test(future))throw Error("Use at most eight packets from A B M P N.");
  const countdown=mode==="countdown", square=mode==="square";
  if(countdown)future="";
  if(!square&&word.split("-").length>word.split("+").length)
    throw Error("A negative total needs the equal counts mode.");
  const table=opcodes(trit);
  const wire=ops=>reverse(ops).split("").map(c=>c===" "?B:expand(table[c][0])).join("");
  const input=compile(word,square), n=input.length;
  const slot=countdown?18*n+1:Math.ceil((54*n+18)/32), tick=384*slot+36;
  const program=input.repeat(countdown?32:3)+"B"+" ".repeat(countdown?14:32*slot-54*n-18);
  const target=GUARD.slice(-24)+wire(future);
  const prefix=countdown?"":preload(tick,target);
  const seed=row(prefix+HEADER+GUARD+wire(program)+trit.states[1],-prefix.length);
  const limit=tick+(countdown?384*word.length:228*future.length);
  const sim=packedOrbit(seed,limit,limit-420-prefix.length,limit+420);
  const events=[];

  const read=(t,j,id,label,role,info)=>{
    const raw=sim.read(t,j,16), value=trit.states.indexOf(raw);
    if(value<0)throw Error(`No trit at tick ${t}`);
    const e={tick:t,site:j,id,label,value,role,info,raw,taps:value===2?[1,12]:[8]};
    events.push(e);return e;
  };
  events.push({tick:0,site:0,id:"Start",label:"Initialize",value:"·",role:"Clock",raw:HEADER,taps:[],
    info:"The same 27 header cells start every run. The incoming trit starts at 1."});
  const timing=sim.read(tick-36,tick-36,67);
  if(timing!==HEADER+GUARD)throw Error("The guard changed too early.");
  events.push({tick:tick-36,site:tick-36,id:"Guard",label:"Clock returns",value:"·",role:"Clock",
    raw:timing.slice(0,27),taps:[],info:"The header returns. In 36 ticks the first sixteen sites will hold the answer."});
  if(!countdown&&sim.read(tick,tick-target.length,target.length)!==target)
    throw Error("The next program was not reconstructed.");
  for(let j=tick;j<=limit;j+=384){
    const e=read(j,j,countdown?"Poll "+(events.length-1):"Test","Zero test","Trit","");
    if(e.value>1)throw Error("Unexpected test output.");
    e.info=e.value===0?"The reader has arrived. Cell 8 of the trit is zero.":
      countdown?"Cell 8 is one. Poll again after 384 ticks.":"The guard survived through this sample. Cell 8 of the trit is one.";
    if(!countdown||e.value===0)break;
  }
  const test=events[2];
  let last=test;

  for(const op of future){
    const before=last.value, [,outputs,times]=table[op], dt=times[before];
    last=read(last.tick+dt,last.site+dt-326,op,names[op],"Trit",
      `Trit ${before} becomes ${outputs[before]} in ${dt} ticks. ${dt===228?"The high input adds a 12-tick beat.":dt===204?"This input saves one beat.":"The packet takes its usual 18 beats."}`);
    if(last.value!==outputs[before])throw Error("Unexpected state after the test.");
  }
  const end=events.at(-1).tick;
  const checkpoints=events.map(e=>e.tick);
  const index=t=>events.findLastIndex(e=>e.tick<=t);
  const center=t=>{
    if(t<=tick||countdown)return t+8;
    const i=index(t),e=events[i],next=events[i+1];
    return Math.round(e.site+8+(next?(next.site-e.site)*(t-e.tick)/(next.tick-e.tick):0));
  };
  const regions=t=>{
    if(t<tick && t%12===0)return [[t,27,"pulse"],[t+27,40,"data"]];
    const e=events[index(t)];
    if(t===e.tick)return [...e.taps.map(i=>[e.site+i,1,"data"]),[e.site,e.raw.length,"pulse"]];
    return [];
  };
  return {...sim,mode,word,future,events,checkpoints,center,regions,index,end,span:106,
    test,tick,lead:Math.max(0,tick-120),prefix,slot};
}
