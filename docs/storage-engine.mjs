// Six independent layouts. The controller below reads physical rows. Only
// diagnostic copies apply a single change, immediately after its sample.
import {row,get} from "./engine.mjs";
import {B} from "./packet-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {signed,bankPrefix,rulerTaps,delays,sevenInput} from "./storage-data.mjs";

export const storage={
  store:["NAND store","11111/2","Word / address",2,1],
  reread:["Two stored bits","3","Digit",2,1],
  bank:["Returning pair","10","U and V",0],
  signed:["Signed register","-3","Integer",0],
  seven:["Recurring answer","11","X and Y",0],
  actions:["Four-cell actions","1000/1/1000/1","Hex actions",16,5],
};
const reverse=s=>[...s].reverse().join("");
const binary=(v,n)=>v.toString(2).padStart(n,"0");
const little=(v,n)=>reverse(binary(v,n));
const step=u=>u^((u>>>1)|(u>>>2));
const bitPair=s=>{if(!/^[01]{2}$/.test(s))throw Error("Enter two input bits.");};
const diagnostic=(d,t,site)=>d?new Map([[t,site]]):undefined;

// A right-moving ray depends only on itself and rays farther right. For a
// blank right tail the last chunk supplies permanent zeros. Store one out
// of 64 frames. This avoids a quadratic cone even for 300,000-tick runs.
function rayOrbit(seed,end,flips) {
  const start=-512, words=18, stride=64, data=new Uint32Array(words);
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

// Set six new cells per gate by triangular inversion. These equations are
// independent of the single initial operand at ray zero.
function encode(commands,a){
  let strip=0;
  for(let i=0;i<commands.length;i++) {
    const setup=8+16*Number(commands[i]);
    for(let k=5;k>=0;k--){
      strip<<=1;
      let y=strip;
      for(let j=0;j<3*i;j++)y=step(y);
      strip|=(y^(setup>>>k))&1;
    }
  }
  return strip|(a<<(6*commands.length));
}
function period(x) {
  let y=step(x);
  for(let p=1;p<=32768;p*=2){
    if(x===y)return p;
    for(let j=0;j<p;j++)y=step(y);
  }
  throw Error("No short period for this word.");
}
function store(p) {
  const match=/^([01]{1,5})\/([0-4])$/.exec(p.word);
  if(!match||Number(match[2])>=match[1].length)throw Error("Enter one to five bits, a slash and an address starting at 0.");
  const [,text,index]=match,i=+index,m=text.length;
  const changed=text.slice(0,i)+(1-Number(text[i]))+text.slice(i+1);
  const before=encode(text,p.state),after=encode(changed,p.state);
  const lap=Math.max(period(before),period(after)),edit=3*i,site=-edit-2;
  const seed=row(little(before,6*m+1),-6*m);
  const sim=rayOrbit(seed,lap+3*m,diagnostic(p.flip,edit,site)),events=[];
  for(const turn of [0,1]){
    const base=turn*lap;
    if(sim.read(base,base-6*m,6*m+1)!==little(turn&&p.flip?after:before,6*m+1))throw Error("Store failed to return.");
    for(let k=0;k<m;k++){
      const t=base+3*k,j=base-3*k;
      const e=point(sim,t,j-6,7,[6,4],`${turn+1}.${k}`,(turn?"Reread ":"Command ")+k,"","Input · command");
      const [a,b]=e.value,intervene=p.flip&&!turn&&k===i;
      const command=intervene?1-Number(b):Number(b);
      if(e.raw!=="0001"+b+"0"+a||sim.cell(t+3,j-3)!==1-(a&command))throw Error("Gate disagrees with its physical strip.");
      e.info=(intervene?`At site ${j-2} flip ${b} to ${command} just after this sample. `:
        `Address ${k} supplies ${b} at site ${j-2}. `)+`Read ${a} NAND ${command} three ticks later.`;
      events.push(e);
    }
    events.push(point(sim,base+3*m,base-3*m,1,[0],"Out "+(turn+1),"Pass "+(turn+1),
      turn?`The second pass read ${p.flip?changed:text}. Each command has its own site.`:
      `The whole strip will be ready again at tick ${lap.toLocaleString("en-US")}.`,"Output"));
  }
  // For the comparison table, independently replay the other physical orbit.
  const other=rayOrbit(seed,lap+3*m,diagnostic(!p.flip,edit,site));
  const comparisonRows=Array.from({length:m},(_,k)=>{
    const tick=lap+3*k,site=lap-3*k;
    const pair=run=>[run.cell(tick,site-2),run.cell(tick+3,site-3)];
    return {tick,normal:pair(p.flip?other:sim),edited:pair(p.flip?sim:other)};
  });
  return finish(sim,p,events,{span:84,lap,changed,comparisonRows,edit:[edit,site],comparison:lap+3*i,
    center:t=>t-3*m});
}

function reread(p) {
  if(!/^[0-4]$/.test(p.word))throw Error("Select a digit from 0 to 4.");
  const i=+p.word,d=rulerTaps[i],j=-1-d,lap=384*(1<<i);
  const first=p.state*lap+delays[d],end=first+2*lap+1;
  const seed=row(B.slice(0,14)+"0"+B.slice(15),0,reverse(B),B);
  const sim=packedOrbit(seed,end,end-480,end+480,diagnostic(p.flip,first,first+j-1));
  const events=[point(sim,0,0,20,[14],"Start","One defect","Every digit uses this same initial row.","Changed bit")];
  for(let n=0;n<=2;n++){
    const t=first+n*lap,site=t+j-2,edited=!n&&p.flip;
    const e=point(sim,t,site,3,[0,1,2],"Read "+n,n===0?"First write":"Return "+n,"","D C B");
    const [a,b,c]=e.raw;
    const val=edited?1-Number(b):Number(b);
    e.info=(edited?`After this sample C flips to ${val}. `:"")+`B = ${c}. ${c==="1"?"The OR masks C.":"The OR passes C."} The destination D starts at ${a}.`;
    const out=point(sim,t+1,site+1,1,[0],"Out "+n,"Update D",`The receiving cell computes ${a} XOR (${val} OR ${c}).`,"New D");
    if(+out.value!==(a^(val|c)))throw Error("Return gate mismatch.");
    events.push(e,out);
  }
  return finish(sim,p,events,{span:78,lap,edit:[first,first+j-1],comparison:end,center:t=>t+j});
}

function bank(p) {
  bitPair(p.word);
  const bits=[...bankPrefix],n=bits.length-13;
  bits[n]=p.word[0];bits[n+4]=p.word[1];
  const sim=packedOrbit(row(bits.join(""),-n),216,-500,500,diagnostic(p.flip,5,5));
  const events=[];
  const add=(t,j,id,label,info)=>{
    const e=point(sim,t,j,5,[0,4],id,label,info,"Pair");
    events.push(e);return e.value;
  };
  add(0,0,"Start","Input pair","U and V start four sites apart.");
  add(5,5,"Write","U XOR V, V",p.flip?"Flip the first bit just after this sample.":"These two new values feed a later gate.");
  let nextVisit;
  for(let k=0;k<6;k++){
    const t=32+36*k,j=-14-16*k;
    const pair=add(t,j,"M"+(k+1),"Marker "+(k+1),"");
    events.at(-1).info=pair==="10"?"The bank is available again in four ticks.":"Advance one more 36-tick round. A 10 marker will release the next visit.";
    if(pair==="10"){
      nextVisit??=t+4;
      add(t+4,j-2,"Visit","Bank restored","The writing operation is ready with the remaining program intact.");
    }
  }
  if(events.at(-1).tick!==216)add(216,-96,"End","Six rounds","Follow the marker cycle, which has period three.");
  return finish(sim,p,events,{span:76,edit:[5,5],comparison:32,nextVisit});
}

function integer(p) {
  if(!/^(?:-?[1-4]|0)$/.test(p.word))throw Error("Choose a starting integer from −4 to 4.");
  const patch=signed.patches[Number(p.word)+4];
  const seed=row(patch+signed.header,-patch.length,reverse(B),B);
  const sim=packedOrbit(seed,3072,3072-480,3072+480),events=[];
  for(let i=0;i<=8;i++){
    const t=i*384;
    const e=point(sim,t,t-20,20,signed.taps.map(d=>19-d),i?"+"+i:"Start",i?"Increment "+i:"Signed phase","","Integer");
    let z=0;
    for(let k=0;k<signed.taps.length;k++)if(e.value[k]!==signed.basis[k][z])z|=1<<k;
    if(z>=16)z-=32;
    e.info=`Read ${e.value} at the five taps. Comparing each with the known lower bits gives ${z}.`;
    if(z!==Number(p.word)+i)throw Error("The physical phase does not match the signed count.");
    e.value=String(z);events.push(e);
  }
  return finish(sim,p,events,{span:84,center:t=>t-8});
}

function seven(p) {
  bitPair(p.word);
  const [x,y]=p.word;
  const literals={x,y,X:1-x,Y:1-y};
  const data=sevenInput.pattern.replace(/[xyXY]/g,k=>literals[k]);
  const seed=row(data,sevenInput.start,sevenInput.left);
  const sim=packedOrbit(seed,7056,-3800,500),events=[];
  for(const [id,t] of [0,672,6720,6832,6944,7056].entries()){
    const start=-49*t/112;
    const e=point(sim,t,start,6,[5],id<2?"S"+id:"Y"+(id-2),
      id===0?"Initial state":id===1?"First input":id===2?"AND result":"Return "+(id-2),"","Bit 5");
    const state=sevenInput.states.indexOf(e.raw);
    if(state<0||id>=2&&+e.value!==(x&y))throw Error("Seven-state packet mismatch.");
    e.info=`State ${state} occupies six sites. `+(id<2?"The next active slot will rotate the state if its input is 1.":
      `The rightmost site reads ${x} AND ${y}. The packet travels another 49 sites left in 112 ticks.`);
    events.push(e);
  }
  return finish(sim,p,events,{span:80,center:t=>Math.round(3-49*t/112)});
}

// Evolve all sixteen inputs as sixteen lanes. The thirteen bits distinguish
// the actions by the parity constraint proved in ActionTable.lean.
const key=([d,c,b,a])=>(a&1)|((b&3)<<1)|((c&15)<<3)|((d&63)<<7);
let first;
export function actionPhases(){
  if(first)return first;
  const lanes=new Uint16Array(32);
  lanes.set([0xff00,0xf0f0,0xcccc,0xaaaa]);
  for(let i=0;i<26;i++)if((40198734>>>i)&1)lanes[i+4]=65535;
  const seen=new Int32Array(8192).fill(-1);
  for(let t=0;t<65536;t++){
    const k=key(lanes);
    if(seen[k]<0)seen[k]=t;
    for(let i=0;i<30;i++)lanes[i]^=lanes[i+1]|lanes[i+2];
  }
  if(seen.includes(-1))throw Error("Incomplete action clock.");
  return first=seen;
}
function apply(k,q){
  const a=q&1,ab=q&3,abc=q&7,bit=i=>(k>>>i)&1;
  const parity=bit(3)^bit(4)^bit(5)^bit(6);
  const d=abc<6?bit(7+abc):parity^bit(7+a)^bit(9+a)^bit(11+a);
  return q^bit(0)^(bit(1+a)<<1)^(bit(3+ab)<<2)^(d<<3);
}
function actions(p){
  const codes=p.word.split("/");
  if(codes.length>4||!codes.every(s=>/^[0-9A-F]{1,4}$/.test(s)&&parseInt(s,16)<8192))
    throw Error("Enter up to four hex codes from 0 to 1FFF separated by slashes.");
  const phase=actionPhases(),ticks=[0],expected=[p.state];
  let all=Array.from({length:16},(_,i)=>i);
  for(const s of codes){
    all=all.map(q=>apply(parseInt(s,16),q));
    const cols=[3,2,1,0].map(b=>all.reduce((acc,q,i)=>acc|(((q>>>b)&1)<<i),0));
    ticks.push(65536*ticks.length+phase[key(cols)]);
    expected.push(all[p.state]);
  }
  const seed=row(binary(p.state,4)+little(40198734,26));
  const sim=rayOrbit(seed,ticks.at(-1));
  const events=ticks.map((t,i)=>{
    const e=point(sim,t,t,4,[0,1,2,3],i?"A"+i:"Start",i?"Code "+codes[i-1]:"Input register",
      i?`Tick ${t} is the first matching phase on lap ${i}. Changing the requested actions changes the sampling times alone.`:
        "D, C, B, A are the first four cells. The next 26 cells supply the same clock for every action.","D C B A");
    if(e.value!==binary(expected[i],4))throw Error("Action did not match the selected tick.");
    return e;
  });
  return finish(sim,p,events,{span:72,center:t=>t+8});
}

const run={store,reread,bank,signed:integer,seven,actions};
export function storageRun(_spec,{mode="store",word=storage[mode]?.[1],state=storage[mode]?.[4]??0,flip=false}={}){
  if(!Object.hasOwn(storage,mode))throw Error("Unknown circuit.");
  if(!Number.isInteger(state)||state<0||state>=Math.max(1,storage[mode][3]))throw Error("Invalid input state.");
  return run[mode]({mode,word,state,flip:!!flip&&["store","reread","bank"].includes(mode)});
}
