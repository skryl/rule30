import {row,GATES} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {gate,check} from "./readback.mjs";
import {echoRows} from "./transfer-data.mjs";

const seed=(x,width)=>row("01111101"+[...x.toString(2).padStart(width,"0")].reverse().join(""),-7,"1011111");
const signals=["001010100111000","001010100011110"];
function marks(sim){
  const hits=[];
  for(let t=0;t<=sim.end;t++){
    const answer=signals.indexOf(sim.read(t,-6,15));
    if(answer>=0)hits.push({t,answer});
  }
  return hits;
}
const mark=(sim,m,label,info)=>point(sim,m.t,-6,15,[13],"Hit",label,info,"Report");
function feedback(sim,m,events){
  const {t,answer:q}=m,u=t+(q?8:16);
  check(sim.cell(t+3,2)===q&&sim.read(t+7,1,2)===""+q+q&&sim.read(u,3,2)===""+q+q);
  check(sim.read(u+7,1,2)===""+(1-q)+(1-q));
  events.push(point(sim,t+3,2,1,[0],"R","The answer reaches site 2",
    "The detector reports a local pattern. Its result also survives in the running register.","Result"),
    point(sim,u,3,2,[0,1],"In","Both NAND inputs receive the answer",
      `The answer is ${q}, so the next instruction runs after ${u-t} ticks. Sites 3 and 4 supply identical operands.`,"Inputs"),
    point(sim,u+7,1,2,[0,1],"¬","NAND returns the complement",
      "NAND of a bit with itself inverts it. The clock continues after this sample.","Pair"));
}

export function marked(p){
  if(!/^[0-9A-F]\/[0-9A-F]\/[AB]$/.test(p.word))throw Error("Enter G/H/A or G/H/B. Use one hex digit per gate.");
  const [g,h]=p.word.split("/").map(x=>parseInt(x,16)),side=+p.word.endsWith("B"),a=p.state>>1,b=p.state&1;
  const prog=(echoRows[side*16+h]>>BigInt(25*g))&0x1ffffffn;
  const input=seed(prog|BigInt(a<<6|b<<13),25);
  let sim=packedOrbit(input,461,-550,550),hits=marks(sim);
  const first=hits[0],edit=[first.t+3,2];
  if(p.flip){
    sim=packedOrbit(input,461,-550,550,new Map([edit]));
    hits=marks(sim);
  }
  const second=hits[1],q=gate(g,a,b),v=q^Number(p.flip),saved=side?b:a;
  check(first.answer===q&&second.answer===gate(h,saved,v)&&second.t<=437);
  const events=[point(sim,0,7,8,[0,7],"AB","Choose the input pair",
    `The first gate is ${GATES[g].name}. Its result and the original ${side?"B":"A"} feed ${GATES[h].name}. The two inputs occupy sites 7 and 14.`,"A · B"),
    mark(sim,first,"First marked instruction","The first occurrence of either detector pattern gives the first gate output."),
    point(sim,first.t+3,2,1,[0],"R","Use one cell as the latch",
      p.flip?"After this sample the comparison reverses this bit, leaving every other cell alone.":"Change only this site to replace the first result for the second gate.","Latch"),
    point(sim,first.t+7,1,2,[0,1],"V","Read the stored pair",
      `Two physical copies now contain ${v}. The next NAND receives this bit twice.`,"Latch pair")];
  const u=first.t+(v?8:16);
  check(sim.read(first.t+7,1,2)===""+v+v&&sim.read(u,3,2)===""+v+v);
  if(u<second.t)events.push(point(sim,u,3,2,[0,1],"In","A NAND starts",
    `The stored bit sets a gap of ${u-first.t} ticks. Both operands now equal that bit.`,"Operands"));
  events.push(mark(sim,second,"Second marked instruction",
    `The second report gives ${GATES[h].name} of ${saved} and ${v}. The same detectors were checked on every intervening tick.`));
  feedback(sim,second,events);
  return finish(sim,p,events,{span:94,comparison:second.t,edit,reports:[first,second]});
}

export function outpost(p){
  const nand=p.mode==="outpost",wire=p.mode==="returnline";
  if(!(nand?/^(7|163|274)$/:wire?/^(168|248)$/:/^(OR|NOT)$/).test(p.word))
    throw Error(nand?"Choose tick 7, 163 or 274.":wire?"Choose tick 168 or 248.":"Choose OR or NOT.");
  const v=nand?p.state>>2:wire?p.state:p.state>>1,u=wire?0:nand?p.state>>1&1:p.state&1,w=p.state&1;
  const invert=p.word==="NOT",x=0x83d162f5n|BigInt(v)<<1n|
    (nand?1n<<164n|BigInt(u)<<171n|BigInt(w)<<172n:wire?0n:BigInt(1874*invert)<<112n|BigInt(u)<<155n);
  const taps=nand?[[7,166],[163,73],[274,51]]:wire?[[168,55],[248,47]]:[[168,55],[275,35]];
  const edit=taps.find(([t])=>t===+p.word)??taps[0];
  const sim=packedOrbit(seed(x,1),800,-550,760,p.flip?new Map([edit]):undefined);
  const events=[],hit=marks(sim)[0],put=(...args)=>events.push(point(sim,...args));
  put(0,2,1,[0],"V","A near input",
    nand?`Site 2 holds V. The two far inputs at sites 172 and 173 hold ${u} and ${w}.`:
    wire?"A copy of V will travel outside the receiver and return in the first marked instruction.":
    `Site 2 holds V and site 156 holds U. The ${p.word} command is encoded between them.`,"V");
  const read=(pair,value,label,info)=>{
    const [t,x]=pair,changed=p.flip&&edit[0]===t;
    check(sim.cell(t,x)===value);
    put(t,x,1,[0],"R",label,info+(changed?" The comparison changes only this cell after the sample.":""),"Bit");
    return value^Number(changed);
  };
  const q=nand?read(taps[0],u|w,"Two far bits meet","The OR of the remote inputs is stored at site 166."):u;
  const a=read(taps.at(-2),v,"Read a distant copy","V is now visible here. The cells up to site 32 are identical for every input at this time.");
  const out=read(taps.at(-1),nand?1-(a&q):wire?a:invert?1-a:a|q,
    wire?"Copy onto a return path":(nand?"NAND":p.word)+" writes its answer",
    "The answer is still outside the receiver. This site can change the report back at the origin.");
  check(hit.answer===out);
  events.push(mark(sim,hit,"The answer returns","The detector examines sites −6 to 8 on every tick. This is its first matching word."));
  feedback(sim,hit,events);
  return finish(sim,p,events,{span:102,comparison:hit.t,edit,reports:[hit]});
}
