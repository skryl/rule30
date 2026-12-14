import {finish,point} from "./program-trace.mjs";
import {recurrent,returnRun} from "./return-engine.mjs";
import {row} from "./engine.mjs";
import {A,B} from "./packet-engine.mjs";
import {MACRO,opcodes,packedOrbit} from "./weighted-engine.mjs";
import {preload,HEADER,GUARD,border} from "./zero-engine.mjs";
import {packedBuffer} from "./kernel.mjs";

export const programs={
  branch:["Branch loop","XH","Program",2],
  choose:["Two decisions","+.","X and Y",2],
  product:["Multiply and compare","+--","X, Y, Z",0],
  add:["Count into three bits","++","Signs",8],
  router:["Three-bit router","010","Program",8],
  selector:["Computed address","01","U and V",0],
  pulses:["Two gated pulses","11","Pulses",8],
  lookup:["Four-input lookup","6996","Hex table",16],
  ...recurrent
};
const binary=(n,w)=>n.toString(2).padStart(w,"0");
const reverse=s=>[...s].reverse().join("");
const unit="BPBNAB";
const tritMask=[8];
const operation={
  H:["Hold",0,1], X:["Flip",1,0], C:["Clear",0,0], S:["Set",1,1]
};

function assemble(trit,commands) {
  const ops=opcodes(trit), text={" ":B};
  for(const [c,[word]] of Object.entries(ops))text[c]=[...word].map(u=>u==="A"?A:B).join("");
  return [...commands].reverse().map(c=>text[c]).join("");
}

function packet(sim,trit,t,j,id,label,info) {
  const e=point(sim,t,j,16,tritMask,id,label,info,"Flag");
  e.value=+e.value;
  if(trit.states[e.value]!==e.raw)throw Error("Malformed physical trit.");
  return e;
}

function stage(trit,low,high) {
  const code=("A"+low+"A"+high).repeat(3)+"BMB";
  const slot=Math.ceil(18*code.length/32);
  const bits=HEADER+GUARD+assemble(trit,code+" ".repeat(32*slot-18*code.length));
  return {bits,ticks:384*slot+36};
}

// Multiplication by a sign is a choice between three pairs of conjugates.
function factor(u,sign) {
  if(sign==="+")return `A${u}AABA${u}ABA`;
  if(sign==="-")return `AB${u}BABA${u}AB`;
  return `AA${u}B${u}BAAAA`;
}
const square=s=>factor(factor(unit,s),s);

function branches(trit,params) {
  const {mode,word,state}=params;
  const loop=mode==="branch";
  if(loop&&!/^[HXCS]{1,3}$/.test(word))throw Error("Enter one to three commands from H X C S.");
  if(!loop&&!/^[+.-]{2}$/.test(word))throw Error("Enter two signs from + − .");
  const seq=loop?[...word.repeat(2)].map(c=>{
    const [label,l,h]=operation[c];
    return {...stage(trit,l?unit:"",h?unit:""),label,id:c};
  }):[
    {...stage(trit,square(word[0]),unit),label:"First test",id:"If 1",expr:["X","1"]},
    {...stage(trit,unit,square(word[1])),label:"Second test",id:"If 2",expr:["1","Y"]},
  ];
  let text=loop?"":GUARD.slice(-24);
  for(let i=seq.length-1;i>=0;i--)text=(text?preload(seq[i].ticks,text):"")+seq[i].bits;
  const seed=row(text+trit.states[state],-text.length);
  const end=seq.reduce((n,p)=>n+p.ticks,0), last=end-seq.reduce((n,p)=>n+p.bits.length,0);
  const sim=packedOrbit(seed,end,last-440,last+440);
  let t=0,j=0;
  const events=[packet(sim,trit,0,0,"Start","Initialize",
    loop?"One trit holds the starting flag. The same program will run twice.":"The flag selects the expression that can delay the first clock.")];
  for(const [i,p] of seq.entries()) {
    t+=p.ticks;j+=p.ticks-p.bits.length;
    const input=events.at(-1).value;
    const e=packet(sim,trit,t,j,p.id,p.label,"");
    const text=loop?`Round ${1+Math.floor(i/word.length)}. ${p.label} reads ${input} and writes ${e.value}.`:
      `Flag ${input} selected ${p.expr[input]}. The expression is ${e.value?"nonzero":"zero"}.`;
    e.info=text+(seq[i+1]?" The next test starts here.":loop?" Both rounds are complete. The infinite construction restores the left tape.":" The final bit is ready.");
    events.push(e);
  }
  return finish(sim,params,events,{first:seq[0].ticks});
}

function product(trit,params) {
  const {word}=params;
  if(!/^[+.-]{3}$/.test(word))throw Error("Enter three signs from + − .");
  const [x,y,z]=word, scale=u=>factor(factor(u,y),x)+"B"+factor(u,z)+"B";
  const program=scale(scale(unit)), cost=54*program.length+18;
  const slot=Math.ceil(cost/32), t=384*slot+36;
  const patch=preload(t,GUARD.slice(-24));
  const wire=assemble(trit,program.repeat(3)+"B"+" ".repeat(32*slot-cost));
  const seed=row(patch+HEADER+GUARD+wire+trit.states[1],-patch.length-t-8);
  const sim=packedOrbit(seed,t,-440,440);
  const start=point(sim,0,-t-8,27,[],"Start","Load X, Y, Z","The three signs select packet orders inside two nested copies of X × Y − Z.","Header");
  const ready=point(sim,t-36,-44,27,[],"Clock","Final return","The nominal time has arrived. The clock will turn the delay into a trit in 36 ticks.","Header");
  const end=packet(sim,trit,t,-8,"Test","Read site 0","");
  end.info=end.value?"The expression has a nonzero square. Site zero is high.":"The squared difference is zero. Site zero is low.";
  end.label=end.value?"X × Y ≠ Z":"X × Y = Z";
  return finish(sim,params,[start,ready,end],{lead:t-220,center:k=>k-t});
}

function add(trit,params) {
  const {word,state}=params;
  if(!/^[.+-]{1,4}$/.test(word))throw Error("Enter one to four signs.");
  if(word.split("-").length>word.split("+").length)throw Error("Use a nonnegative total.");
  const step=(v,steps)=>{for(let j=0;j<steps;j++){
    v|=border[j]<<7;
    v=(v^(v>>1|v>>2))&127;
  }return v;};
  // Seven cells suffice to distinguish eight phases. No sign enters this table.
  const inputs=[],outputs=new Map();
  const get=s=>s[4]+s[1]+s[0];
  for(let i=0,v=0;i<8;i++,v=step(v,384)){
    inputs.push(reverse(binary(v,7)));
    outputs.set(get(reverse(binary(step(v,36),7))),i);
  }
  const base=36*word.length+1, slot=8*Math.ceil(base/8), tick=384*slot+36;
  const code=[...word].map(c=>MACRO[c]).join("").repeat(32)+"B"+" ".repeat(14+32*(slot-base));
  const seed=row(inputs[state]+HEADER+GUARD+assemble(trit,code)+trit.states[1],-7);
  const end=tick+384*word.length;
  const sim=packedOrbit(seed,end,end-460,end+460);
  const events=[point(sim,0,-7,7,[],"Start","Initialize","The initial seven cells specify the phase. The signs are encoded independently on the right.","Phase")];
  events[0].value=state;
  for(let k=0;k<=word.length;k++){
    const t=tick+384*k, tr=packet(sim,trit,t,t,"","","");
    const e=point(sim,t,t-7,23,[4,1,0,15],"Poll "+(k+1),tr.value?"More to add":"Stop","","Phase");
    e.value=outputs.get(get(e.raw));
    e.flag=tr.value;
    e.info=`Taps ${get(e.raw)} decode to ${e.value}. Flag ${tr.value} ${tr.value?"allows another 384 ticks.":"marks the final sample."}`;
    events.push(e);
    if(tr.value===0)break;
  }
  if(events.at(-1).flag!==0)throw Error("No zero flag before the length bound.");
  return finish(sim,params,events,{lead:tick-160,center:t=>t,outputs});
}

const routeOps=[
  ["0011110110111100110010",15,"10236475"],
  ["0001000011010100",11,"54761032"],
  ["0100110001000",8,"10234567"]
];

function prepend([fixed,t],text) {
  const width=2*t;
  let right=parseInt((fixed+"0100010").slice(0,width).padEnd(width,"0"),2);
  let data="";
  for(let i=text.length-1;i>=0;i--){
    let a=right;
    for(let j=0;j<t;j++)a=(a>>>2)^((a>>>1)|a);
    const b=+text[i]^(a&1);
    data=b+data;
    right=(right>>>1)|(b<<(width-1));
  }
  return data+fixed;
}

function router(params) {
  const {word,state}=params;
  if(!/^[01]{1,24}$/.test(word))throw Error("Enter 1 to 24 binary commands.");
  const ops=[2,...[...word].map(Number)];
  let code="";
  for(const op of ops.slice().reverse())code=prepend(routeOps[op],code);
  const [a,b,d]=binary(state,3);
  const seed=row(code+a+"0"+b+d+"100000",-code.length);
  const end=ops.reduce((t,o)=>t+routeOps[o][1],0);
  const sim=packedOrbit(seed,end,-end-280,280);
  const events=[point(sim,0,0,10,[0,2,3],"Input","Raw bits","Three individual sites set A, B and D. The loader flips D if both controls are zero.","ABD")];
  let t=0,j=0,s=state;
  for(const op of ops) {
    const [p,dt,image]=routeOps[op];
    t+=dt;j+=dt-p.length;
    const e=point(sim,t,j,7,[0,3,6],op===2?"Load":op,op===2?"Toffoli":"Command "+op,"","ABD");
    if(parseInt(e.value,2)!==+image[s])throw Error("The router packet did not match.");
    e.info=`${binary(s,3)} becomes ${e.value} after ${dt} ticks. Read sites ${j}, ${j+3} and ${j+6}.`;
    events.push(e);
    s=parseInt(e.value,2);
  }
  return finish(sim,params,events,{span:56});
}

function selector(params) {
  const {word,flip}=params;
  if(!/^[01]{2}$/.test(word))throw Error("Enter two bits for U and V.");
  const data=0x86f9825e76c50ec50ec50ec50ec03n|(BigInt(word[0])<<95n)|(BigInt(word[1])<<96n);
  const seed=row(reverse(binary(data,116)),-78);
  const sim=packedOrbit(seed,286,-300,500,flip?new Map([[11,11]]):undefined);
  const events=[
    point(sim,0,17,2,[0,1],"Input","Set U and V","All other 114 cells in the patch stay fixed.","UV"),
    point(sim,11,11,1,[0],"S","Compute S",flip?"After this sample, change only this bit. The two inputs stay the same.":"Site 11 now holds (NOT U) AND V. This one bit affects the next encounter.","Selector")
  ];
  if(!flip){
    for(const t of [59,75]){
      const j=t-78;
      const here=sim.cell(t,j+6);
      events.push(point(sim,t,j,11,[6],here?"Read":"Wait",here?"Encounter":"One extra write",
        here?"Cell 6 signals an encounter. Four ticks later the reader has the result.":"Cell 6 is still low. The source writes once more before the encounter.","Arrival"));
      if(here){
        events.push(point(sim,t+4,j+4,5,[0],"Out","Read result","This bit reached the receiver. Both runs share a later observation at site 208.","Output"));
        break;
      }
    }
  }
  events.push(point(sim,286,208,1,[0],"Final","Common read",
    flip?"Compare the ordinary run at this same site. Only the intermediate selector was changed.":"This site and tick are identical for all four inputs. Try flipping the computed selector.","Output"));
  return finish(sim,params,events,{edit:[11,11],span:110});
}

function pulses(params) {
  const {word,state}=params;
  if(!/^[01]{2}$/.test(word))throw Error("Enter exactly two pulse bits.");
  const [target,a,b]=binary(state,3);
  const bits=(target+a+"0"+b).padEnd(8,"0")+word[0]+"0".repeat(63)+word[1];
  const sim=packedOrbit(row(bits),36,-240,280);
  const events=[point(sim,0,0,4,[0,1,3],"Start","Load T, A, B","T is the target. A and B control both writes. The pulses start at sites 8 and 72.","TAB")];
  for(let i=0;i<2;i++){
    const t=i?36:4;
    events.push(point(sim,t,t,1,[0],"P"+(i+1),"Pulse "+word[i],`The physical pulse from site ${2*t} can flip T only when both controls are zero.`,"Target"));
  }
  return finish(sim,params,events,{center:t=>t,span:58});
}

const inputSites=[3,4,9,14];
const seedMask=n=>inputSites.reduce((m,j,k)=>m|(((n>>>k)&1)<<j),44227);
let catalog;
function tables() {
  if(catalog)return catalog;
  const mask=(1n<<401n)-1n,step=x=>((x<<2n)^((x<<1n)|x))&mask;
  const start=Array.from({length:16},(_,n)=>{
    let x=BigInt(seedMask(n));
    for(let t=0;t<520;t++)x=step(x);
    return x;
  });
  const orbit=[start[0]];
  for(let i=1;i<16;i++)orbit.push(step(orbit[i-1]));
  const phases=start.map(x=>orbit.indexOf(x));
  if(new Set(phases).size!==16||phases.includes(-1))throw Error("Lookup phase synchronization failed.");
  const columns=new Uint16Array(34861);
  for(let j=0;j<401;j++)
    for(let t=0;t<16;t++)columns[j]|=(Number(orbit[t]>>BigInt(j)&1n))<<t;
  for(let j=401;j<columns.length;j++){
    const a=columns[j-2],b=columns[j-1];
    if(!b)throw Error("Missing high guard.");
    const first=31-Math.clz32(b&-b);
    let c=0;
    for(let i=0;i<16;i++){
      const t=(first+i)&15;
      c|=(((a^(b|c))>>>t)&1)<<((t+1)&15);
    }
    columns[j]=c;
  }
  const taps=new Int32Array(65536).fill(-1);
  for(let j=0;j<columns.length;j++){
    const col=columns[j]|(columns[j]<<16);
    for(let d=0;d<16;d++){
      const code=(col>>>d)&65535;
      if(taps[code]<0)taps[code]=16*j+d;
    }
  }
  if(taps.includes(-1))throw Error("Missing truth table.");
  catalog={taps,phases};
  return catalog;
}

export function lookupAddress(mask) {
  const {taps,phases}=tables();
  const index=phases.reduce((value,p,i)=>value|(((mask>>>i)&1)<<p),0);
  const address=taps[index];
  return {column:address>>>4,phase:address&15};
}

// Fixed-width prefix in the frame moving left. Each bit depends only on
// itself and the preceding two bits. Column zero is the leftmost black cell.
function leftOrbit(value,end,width) {
  const words=Math.ceil(width/32), {data,kernel}=packedBuffer(words);
  let current=0;
  const stride=Math.max(64,Math.ceil(words*end/6_000_000));
  const saved=[];
  data[0]=value;
  function move(t){
    if(kernel)kernel.left(data.byteOffset,words,t-current);
    else for(let k=current;k<t;k++){
      for(let i=words-1;i>=0;i--){
        const x=data[i],y=data[i-1]??0;
        data[i]=((x<<2)|(y>>>30))^(x|(x<<1)|(y>>>31));
      }
    }
    current=t;
  }
  for(let i=0;i<=end;i+=stride){move(i);saved.push(data.slice());}
  const cell=(t,x)=>{
    const j=x+t;
    if(j<0)return 0;
    if(j>=width||t<0||t>end)throw Error("Column outside computed prefix");
    if(current!==t){
      const base=t-t%stride;
      if(current>t||current<base){current=base;data.set(saved[base/stride]);}
      move(t);
    }
    return (data[j>>>5]>>>(j&31))&1;
  };
  const read=(t,x,n)=>Array.from({length:n},(_,i)=>cell(t,x+i)).join("");
  return {cell,read,end,seed:row(reverse(binary(value,16)))};
}

function lookup(params) {
  const {word,state}=params;
  if(!/^[0-9A-F]{4}$/.test(word))throw Error("Enter a four-digit hexadecimal table, for example 6996.");
  const table=parseInt(word,16), {column,phase}=lookupAddress(table);
  const t=551880+phase;
  const sim=leftOrbit(seedMask(state),t+48,column+520);
  const events=[point(sim,0,0,16,inputSites,"Start","Load A, B, C, D","The mask chooses the tap. Only these four cells change with the input.","Input")];
  for(let i=0;i<4;i++){
    const tick=t+16*i;
    const e=point(sim,tick,column-tick,1,[0],"Read "+(i+1),i?"Repeat":"Read the table",
      `Column ${column}, phase ${phase}. Index ${state} selects a bit of 0x${word}. Read again 16 ticks later.`,"Output");
    if(+e.value!==((table>>>state)&1))throw Error("Wrong lookup result.");
    events.push(e);
  }
  return finish(sim,params,events,{span:116,lead:t-80,center:k=>Math.round(7+(column-7)*Math.min(1,k/t))-k,
    column,phase,table});
}

export function programRun(spec,{mode="branch",word=programs[mode]?.[1],state=programs[mode]?.[4]??0,flip=false}={}) {
  if(!Object.hasOwn(programs,mode))throw Error("Unknown program.");
  if(!Number.isInteger(state)||state<0||state>=Math.max(1,programs[mode][3]))throw Error("Invalid input state.");
  const p={mode,word,state,flip:["selector","chain","forward"].includes(mode)&&flip};
  switch(mode){
    case "branch":case "choose":return branches(spec.trit,p);
    case "product":return product(spec.trit,p);
    case "add":return add(spec.trit,p);
    case "router":return router(p);
    case "selector":return selector(p);
    case "pulses":return pulses(p);
    case "lookup":return lookup(p);
    default:return returnRun(spec.trit,p);
  }
}
