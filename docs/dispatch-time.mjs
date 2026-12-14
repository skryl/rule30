import {row,GATES} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {gate,check} from "./readback.mjs";
import {dispatch} from "./controller-data.mjs";

function instructions(sim){
  const hits=[];
  for(let t=1;t<=sim.end;t++){
    if(sim.read(t,-6,8)!=="00101010")continue;
    const u=sim.cell(t,3),v=sim.cell(t,4),send=sim.read(t-1,-6,10)==="1010101110"&&sim.read(t-1,4,2)!=="00";
    const tagged=sim.read(t,5,4)==="1"+(u^v)+(1-u)+(1-v);
    check(sim.cell(t,2)===0);
    hits.push({t,u,v,send,tagged});
  }
  return hits;
}

export function pace(p){
  if(!/^[0-9A-F]\/[0-9A-F]$/i.test(p.word))throw Error("Choose two gates like 6/E.");
  const [g,h]=p.word.split("/").map(k=>parseInt(k,16)),a=p.state>>1,b=p.state&1;
  const x=13|(a<<1)|(b<<4)|(dispatch[g+16*h]<<5);
  const seed=row("01111101"+[...x.toString(2).padStart(20,"0")].reverse().join(""),-7,"1011111");
  let sim=packedOrbit(seed,328,-560,560),hits=instructions(sim);
  const tag=hits.find(e=>e.tagged),transfer=hits.find(e=>e.t>=tag.t&&e.send);
  check(tag.t<=117&&tag.u===gate(g,a,b)&&tag.v===gate(h,a,b)&&transfer.t<=tag.t+136);
  const edit=[transfer.t+3,2];
  if(p.flip){
    sim=packedOrbit(seed,328,-560,560,new Map([edit]));
    hits=instructions(sim);
  }
  const events=[point(sim,0,2,4,[0,3],"AB","A short program",
    `The only input sites are 2 and 5. A 15-bit program requests ${GATES[g].name} and ${GATES[h].name}. The reader watches for four distinct 15-cell patterns.`,"Inputs")];
  const intervals=[];
  for(let i=0;i<hits.length-1;i++){
    const {t,u,v,send}=hits[i],first=t===tag.t,capture=t===transfer.t,nand=1-(u&v);
    const stored=sim.cell(t+7,2),gap=hits[i+1].t-t;
    check(stored===(nand^Number(capture&&p.flip))&&sim.cell(t+7,1)===stored&&gap===(stored?8:16));
    if(t<tag.t)continue;
    if(first)check(hits[i].tagged);
    intervals.push({t,u,v,stored,gap,send});
    const title=first?"Read the two requested gates":capture?"A writable transfer":"Another NAND instruction";
    events.push(point(sim,t,-6,15,[9,10],first?"GH":"In",title,
      `Sites 3 and 4 supply ${u} and ${v}. ${first?"This is the first marked pair. Site 6 gives their parity. ":""}NAND produces ${nand}.`,"Operands"));
    if(capture){
      check(sim.cell(t+3,2)===nand);
      events.push(point(sim,t+3,2,1,[0],"Hold","Result in the latch",
        "The comparison flips just this bit after the sample. Watch how long it takes for the clock word to return.","Site 2"));
    }
    events.push(point(sim,t+7,1,2,[1],"Out",`Next interval · ${gap} ticks`,
      `Both cells store ${stored}. The next instruction starts at ${t+gap}, exactly ${gap} ticks after the previous one. No clock word occurred between them.`,"Result"));
    if(t>transfer.t&&intervals.length>=4){
      events.push(point(sim,t+gap,-6,8,[7],"Go","The clock returns","The same eight-cell word starts another NAND. This schedule runs indefinitely.","Site 1"));
      break;
    }
  }
  return finish(sim,p,events,{span:84,intervals,edit,comparison:transfer.t+7,tag,lead:Math.max(0,tag.t-20)});
}


// The scheduled sampler reconstructs a timer from a reference wall only.
// Input bits are added to the opposite side after that reconstruction.
const W=[14,10,3,2,2,3,9];
function timer(date){
  let y=Uint8Array.of(1);
  for(let t=date;t>=0;t--){
    const x=new Uint8Array(y.length+4);
    let right=W[1]>>(t%4)&1;
    x[0]=t===date?0:W[0]>>(t%4)&1;
    for(let j=0;j<x.length-1;j++){
      const bit=j<y.length?y[j]:Number(j===y.length+1);
      x[j+1]=bit^(x[j]|right);
      right=x[j];
    }
    y=x;
  }
  return y.reverse().join("");
}

export function timed(p){
  if(!/^(?:0|[1-9][0-9]?|1[01][0-9]|12[0-8])$/.test(p.word))throw Error("Enter a round from 0 through 128.");
  const n=+p.word,date=27+8*n,arm=timer(date);
  const [a,b,c]=[...p.state.toString(2).padStart(3,"0")].map(Number);
  const data=Array.from({length:175},(_,i)=>W[(i+1)%7]&1);
  [1,a,b,c].forEach((bit,i)=>data[14+42*i]=bit);
  const seed=row(arm+data.join(""),-6-arm.length,"01","0100110");
  const sim=packedOrbit(seed,date+64,-550,800),events=[],answers=[];
  for(let t=0;t<=sim.end;t++)if(sim.read(t,-7,2)==="01")answers.push(t);
  check(answers.length===1&&answers[0]===date&&sim.read(date,-7,16)==="0100001101100011");
  const answer=sim.cell(date,9),functions={13:1-a,38:a&b,39:1-(a&b),40:(1-a)|b,52:a|(b&c)};
  check(!Object.hasOwn(functions,n)||functions[n]===answer);
  events.push(point(sim,0,50,85,[0,42,84],"ABC","Three independent data bits",
    "The timer is entirely to the left. The processor starts at site 8. The data sit at sites 50, 92 and 134.","A · B · C"));
  events.push(point(sim,date-8,-7,17,[0,1],"Wait","One pass to go",
    "Both 17-cell patterns start with 01. This pair is still absent at the left edge of the detector.","First pair"));
  events.push(point(sim,date,-7,17,[16],"Out","One report",
    `The last bit chooses the ${answer?"positive":"negative"} pattern. The date depends only on the programmed round. The answer comes from site 9.`,"Result"));
  events.push(point(sim,date+64,-7,2,[0,1],"End","No second report",
    "Site −7 is now permanently high. Neither detector can ever start with 01 again.","First pair"));
  return finish(sim,p,events,{span:132,date,answer});
}

export function transit(p){
  if(!/^[01]{9}$/.test(p.word))throw Error("Choose the nine physical bits to find, for example 110101001.");
  let w=1,data="";
  for(let i=0;i<3685;i++){
    data+=w&1;
    w=(w>>1)|(((w^((w>>1)|(w>>2)))&1)<<10);
  }
  const sim=packedOrbit(row(data),1838,-550,2430);
  const visits=new Map(),events=[],size=[];
  for(let t=0;t<=sim.end;t++){
    const raw=sim.read(t,t,9);
    if(!visits.has(raw))visits.set(raw,t);
    size.push(visits.size);
  }
  check(visits.size===512);
  const match=visits.get(p.word),all=size.indexOf(512);
  const dates=new Set([0,match,all,sim.end,...[16,32,64,128,256,384].map(n=>size.indexOf(n))]);
  for(const t of [...dates].sort((a,b)=>a-b)){
    const label=t===match?"The requested word":t===all?"All 512 words":t?"A moving window":"A finite seed";
    events.push(point(sim,t,t,9,[0,1,2,3,4,5,6,7,8],t===match?"Hit":size[t],label,
      `The nine cells starting at site ${t} show ${sim.read(t,t,9)}. ${size[t]} distinct words have appeared by now. The nine readers move one site right per tick.`,"Nine bits"));
  }
  return finish(sim,p,events,{span:92,match,all,center:t=>t+4});
}
