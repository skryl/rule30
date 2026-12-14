// These readers compare physical words on two separately prepared rows,
// or follow the record and the next operation on a single row.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {ribbonLayout,ribbonSeed} from "./compass_ribbon.mjs";
import {detector} from "./commands.mjs";
import {check} from "./readback.mjs";
import data from "./observe-data.mjs";

const reverse=s=>[...s].reverse().join("");
const load=(west,width,word)=>row(reverse(BigInt(west).toString(2).padStart(width,"0"))+
  reverse(BigInt(word).toString(2)),1-width);

function raySeed(r,i){
  const {origin,tail}=r.visits[i],end=tail+60,start=-end-600;
  const seed=load(r.visits[i].west,origin+1-start,r.word);
  return {seed:{...seed,start},end};
}

export function rayread(p){
  if(!Object.hasOwn(data.rays,p.word))throw Error("Pick a pair of visits. Try 1/3, 0/2 or 2/4.");
  const r=data.rays[p.word],{depth,which,start,visits}=r;
  const {origin,k,elapsed,tail}=visits[p.state],other=visits[1-p.state].k;
  const {seed,end}=raySeed(r,p.state);
  const sim=packedOrbit(seed,end,-520,origin+550);
  const peer=packedOrbit(raySeed(r,1-p.state).seed,other*748+depth,start-512,start+526);
  const t=748*k,u=748*other,at=start+1;
  const a=sim.read(t,at,512),b=peer.read(u,at,512);
  const common=[...a].findIndex((v,i)=>v!==b[i]);
  check(common>46&&sim.read(t,start-511,512)===peer.read(u,start-511,512));
  const pair=sim.read(t+depth,at+depth,2),second=peer.read(u+depth,at+depth,2);
  const key=x=>x[0]+String(+x[0]|+x[1]);
  for(let j=0;j<depth;j++)
    check(key(sim.read(t+j,at+j,2))===key(peer.read(u+j,at+j,2)));
  check(key(pair)[which]!==key(second)[which]);
  const pad=(depth+which)%2,loaded=t+depth+which+pad+180,site=start+depth-pad-25-72+36;
  const {first,locked}=detector(sim,tail+60);
  const events=[],put=(...args)=>events.push(point(sim,...args));
  if(t)put(0,origin+1,47,[3,35,46],"In",`Run ${k} store ${k===1?"command":"commands"}`,
    "The input word is the same for both runs. The left patch prepares the chosen number of writes and brings the resulting word to the same reader.","Bits + H");
  put(t,at,47,[3,35,46],"H",`Visit ${k} reaches the reader`,
    `The two registers and H agree. Comparing visits ${k} and ${other}, the first ${common} cells agree. At site ${at+common} they hold ${a[common]} and ${b[common]}.`,"Bits + H");
  put(t+depth,at+depth,2,[0,1],"Scan",`A difference after ${depth} steps`,
    `The other visit shows ${second} here. The reader tests ${which?"whether either bit is one":"the first bit"}. All earlier tests agree.`,"Pair");
  put(loaded,site,1,[0],"Load","Transfer the difference into a register",
    `A short insert and six additions put the new high bit at site ${site}. Change the visit to compare this exact stage.`,"High bit");
  const driven=12*((tail-elapsed-30)/30);
  put(elapsed,driven+1,42,[3,35],"Map","Recode for the detector",
    "A three-state cycle converts the register difference into a decision. The prepared blocks to the left now carry it toward site 2.","Bits");
  put(tail,2,1,[0],"Test","Arrive at the fixed test",
    "If this cell is one, the next tick produces 01 at sites 0 and 1. Otherwise the row goes into a permanently silent set.","Bit");
  check((first===tail+1)===(sim.cell(tail,2)===1)&&sim.cell(loaded,site)===1-sim.cell(tail,2));
  put(first??locked,0,2,[0,1],"End",first?"First report":"Permanent silence",
    first?"This is the first 01 at sites 0 and 1. The simulator checked every preceding tick.":
    "No earlier tick reported. Sites 1–13 now have a pattern proved to keep 01 away from the detector forever.","Sites 0–1");
  const stages=events.slice(-6);
  const steps=stages.map((e,i)=>({t:i?stages[i-1].tick:0,after:e.tick,tag:["Store","Scan","Load","Recode","Test","End"][i],
    result:e.value,reads:[[e.tick,e.label]]}));
  return finish(sim,p,events,{span:116,ray:{k,other,common,depth,loaded,site,first,locked},
    schedule:[`Visit ${k} · one shared reader`,steps,
      `Switch to visit ${other} to compare stages. A different pair needs its own reader. The two runs have different warm-up times.`]});
}

export function ribbon(p){
  if(!/^[01]{3}(\/[01]{2}(\/[01])?)?$/.test(p.word))
    throw Error("Try 111 for a bare gate, 111/10 with two stored bits or 011/10/1 for negative control.");
  const [input,mem="",sign="0"]=p.word.split("/"),[c,a,b]=Array.from(input,Number);
  const mode=!mem?"bare":+sign?"negative":"positive";
  const {ticks:t,distance:d}=ribbonLayout(mode,mem.length);
  const seed=ribbonSeed(c,a,b,mode,mem),edit=[0,d];
  const make=flip=>packedOrbit(seed,t+1,-520,t+d+560,flip?new Map([edit]):undefined);
  const sim=make(p.flip),peer=make(!p.flip);
  const effective=b^Number(p.flip),out=c^(a&(effective^+sign)),events=[];
  const put=(...args)=>events.push(point(sim,...args));
  put(0,-mem.length,mem.length+2,[mem.length,mem.length+1],"In","Start with target C and control A",
    `Site 0 holds C. Its neighbor holds A. The remote bit B starts at site ${d}.`+(mem?" Two saved bits sit at sites −2 and −1.":""),"C · A");
  const steps=[];
  // Find the first site that would differ had we toggled only B.
  for(const j of [1,Math.floor(t/4),Math.floor(t/2),Math.floor(t*3/4),t-1]){
    let x=Math.max(d-j,j-mem.length);
    while(x<d+j&&sim.cell(j,x)===peer.cell(j,x))x++;
    check(sim.cell(j,x)!==peer.cell(j,x));
    put(j,x,1,[0],"B"+(steps.length+1),"Trace the effect of B",
      `Site ${x} would hold ${peer.cell(j,x)} if the remote input alone changed. It is the first difference at or to the right of the moving memory.`,"Cell");
    steps.push({t:steps.at(-1)?.after??0,after:j,result:sim.cell(j,x),tag:"x "+x,reads:[[j,"Changing B affects this site"]]});
  }
  check(sim.read(t,t-mem.length,mem.length+2)===mem+out+a);
  if(!mem)check(sim.cell(t,t+d)===effective);
  const change=+sign?"¬B":"B";
  put(t,t-mem.length,mem.length+2,[mem.length,mem.length+1],"Gate",`C XOR (A AND ${change})`,
    `The target is ${out} and A is still ${a}. `+(mem?`Both saved bits are back, ready to use.`:
    `B reappears at site ${t+d}.${a?"":" With A off, B cannot change this target."}`),"New C · A");
  steps.push({t:t-1,after:t,result:out,tag:"Target",reads:[[t,"Control A = "+a]]});
  if(mem){
    const y=+mem[0]^(+mem[1]|out);
    check(sim.cell(t+1,t-1)===y);
    put(t+1,t-1,1,[0],"Next",mem[0]==="1"?"Use the result in a NOR":"Use the result in an OR",
      `Sites ${t-2} to ${t} held ${mem}${out}. Rule 30 uses both saved bits and the new target in the very next tick.`,"Result");
    steps.push({t,after:t+1,tag:"Next",result:y,reads:[[t,`Memory ${mem} · target ${out}`]]});
  }
  return finish(sim,p,events,{span:98,edit,comparison:t,ribbon:{d,t,out},
    schedule:[`Control from site ${d}`,steps,
      "The first five tiles track cells sensitive to B. The last tiles show the gate and, with two saved bits, the following operation."]});
}

export function shuttle(p){
  if(!/^[01]{4}$/.test(p.word))throw Error("Enter four bits P, Q, A and B. Try 0010 or 1010.");
  const [v,q,a,b]=Array.from(p.word,Number),raw=145606^v^(4106*q)^(1664*a)^(16384*b);
  const seed=load(data.shuttle,3*data.period+1,raw),edit=[1393,43];
  const sim=packedOrbit(seed,2*data.period,-520,1960,p.flip?new Map([edit]):undefined);
  const events=[],put=(...args)=>events.push(point(sim,...args)),steps=[];
  const c=1-(v|q),choice=c^Number(p.flip);
  put(0,1,15,[0,3,10,14],"In","Four independent inputs",
    "The first NOR uses P and Q. Its record determines whether A or B supplies the first writable transfer.","P Q A B");
  let next=v;
  for(let i=0;i<4;i++){
    const far=i%2,t=data.period*Math.floor(i/2)+(far?811:0),after=t+(far?1459:811);
    const record=t+(far?582:302),reload=t+(far?648:324),x=far?43:15;
    const read=t+(far?1370:766),y=far?57:29;
    const stored=sim.cell(record,x),h=sim.cell(reload,1),d=sim.cell(read,y+1),result=sim.cell(after,1);
    check(stored===next&&h===(stored^Number(i===1&&p.flip))&&sim.cell(read,y)===h);
    check(sim.cell(read+1,y)===result&&result===1-(h|d));
    const chosen=i===1+choice,src=choice?"B":"A";
    if(!i)check(result===c);
    if(i===1)check(sim.cell(record,1404)===a&&sim.cell(record,1408)===b);
    if(chosen)check(h===0&&d===(choice?b:a));
    put(record,1,x,[x-1],"W"+(i+1),`Write at site ${x}`,
      `The ${x-1} cells to its left in this window have reset. `+(i===1?
      `A and B are also visible far away at 1,404 and 1,408.${p.flip?" Flip this record immediately after this tick.":""}`:
      "The record survives and travels back to site 1."),"Record");
    put(reload,1,1,[0],"R"+(i+1),"Reload at home",
      i===1?`The recovered value ${h} makes ${src} the first writable source.`:
      `The returning ${h} now travels to a gate. A zero lets the operand affect the result.`,"Home");
    put(read,y,2,[0,1],"D"+(i+1),chosen?`Read ${src} at site ${y+1}`:h?"The stored one blocks this input":"The stored zero enables this input",
      (chosen?`The first writable gate takes ${src} = ${d}. `:"")+
      (i===0?"The second site holds (NOT P) AND Q. This gives the same NOR as using Q.":"Both candidates run on schedule. A one in the left cell forces the answer to zero."),"H · Data");
    put(read+1,y,1,[0],"G"+(i+1),`NOR(${h}, ${d}) = ${result}`,
      chosen?`The selected answer is NOT ${src}.`:"The answer now travels back to site 1.","Answer");
    put(after,1,1,[0],"H"+(i+1),"Send the answer home",
      "This value supplies the next record. The two stages keep alternating, with later operands taken from the evolving row.","Home");
    steps.push({t,after,tag:!i?"P, Q":chosen?"Read "+src:"Gate "+(i+1),result,
      reads:[[record,`Write ${stored} at ${x}`],[reload,"Reload "+h],[read,`NOR(${h}, ${d})`]]});
    next=result;
  }
  return finish(sim,p,events,{span:110,edit,comparison:1459,shuttle:{choice,steps},
    schedule:["Two cycles of the shuttle",steps,
      "The first choice has named operands A and B. Later gates still work, but we only know their input cells. Select a gate to see its return."]});
}
