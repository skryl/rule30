// The initial pulse sequence is compiled backwards. Once playback starts
// there is only Rule 30. Tests for a first report read every physical tick.
import {GATES,row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import * as data from "./controller-data.mjs";

const little=v=>[...v.toString(2)].reverse().join("");
const check=ok=>{if(!ok)throw Error("The physical detector disagrees with the command.");};
const repeat=n=>Array(n).fill(3);
export const program=s=>[...s].flatMap(c=>data.packets[c]);
export const cost=commands=>commands.reduce((t,c)=>t+c+1,0);

export function compile(commands,x,n,gap="0"){
  const patch=Uint8Array.from(data.stopWall.repeat(Math.ceil(n/155)).slice(0,n),Number);
  // A command c gives a zero then c ones. Solve for each earlier row
  // from the known right pair, stopping outside the full viewing cone.
  for(let i=commands.length-1;i>=0;i--){
    for(let k=commands[i];k>=0;k--){
      let a=+(k>0),b=0;
      for(let j=0;j<n;j++){
        const u=patch[j]^(a|b);
        patch[j]=a;b=a;a=u;
      }
    }
  }
  return row(patch.reverse().join("")+gap+little(x),1-n);
}

export function detector(sim,tail){
  for(let t=0;t<=sim.end;t++){
    if(sim.read(t,0,2)==="01")return {first:t,locked:null};
    if(t>=tail&&!((t-tail)%10)){
      const code=parseInt([...sim.read(t,1,13)].reverse().join(""),2);
      if(data.safe.includes(code))return {first:null,locked:t};
    }
  }
  throw Error("No first hit or certificate in the detector window.");
}

export function accumulator(p){
  const choose=p.mode==="select",recall=p.mode==="recall";
  if(choose||recall){
    if(!/^[0-9a-f]$/i.test(p.word))throw Error("Enter one hexadecimal opcode, 0 through F.");
  }else if(!/^[01?-]{1,16}$/.test(p.word))throw Error("Use 1 to 16 instructions. Choose 0, 1, ? or −.");
  const a=p.state>>1,b=p.state&1,g=parseInt(p.word,16);
  const input=choose?0x220ab6n|(BigInt(a)<<13n)|(BigInt(b)<<52n):data.initial;
  const code=choose?"":recall?`${a}${b}-`:p.word;
  const count=choose?data.select[g]:recall?data.passes[g]:0;
  const commands=program(code).concat(count?repeat(count):data.final);
  const tail=cost(commands),limit=tail+800;
  const edit=recall?[300,data.addresses[g]]:undefined;
  const seed=compile(commands,input,limit+600);
  const sim=packedOrbit(seed,limit,-550,780,p.flip?new Map([edit]):undefined);
  const {first,locked}=detector(sim,tail),end=first??locked,events=[],writes=[];
  let bank=null;
  if(choose){
    events.push(point(sim,0,15,40,[0,39],"In","Unchanged data",
      `The inputs always occupy sites 15 and 54. The program to their left requests ${count} passes for ${GATES[g].name}.`,"A · B"));
    const v=point(sim,20,35,1,[0],"XOR","New XOR cell",
      "Only this site changes at tick 20 if you change A alone. Every later difference comes from here.","A XOR B");
    check(+v.value===(a^b));events.push(v);
    if(g===5){
      const f=point(sim,100,15,1,[0],"Back","Return to site 15",
        "The complement of that XOR is back at the original site of A. Now the program changes rhythm.","XNOR");
      check(+f.value===1-(a^b));events.push(f);
    }
  }else{
    for(let i=0;i<=code.length&&100*i<=end;i++){
      const t=100*i,q=sim.cell(t,2),c=code[i]??(recall?"":"?"),op="01".includes(c)&&c!=="";
      if(op)check(sim.cell(t,-5)===+c);
      const next=op?1-(q&+c):0;
      if(op||c==="-"||c==="?"&&!q&&i<code.length)check(sim.cell(t+100,2)===next);
      if(c==="?"&&q)check(first===t+1);
      writes.push({t,q,c});
      if(c){
        const label=op?`NAND with ${c}`:c==="-"?"Clear next":i===code.length?"Final test":"Test register";
        const info=op?`The instruction at −5 and the current bit at 2 give NAND(${c}, ${q}) = ${next}. In 100 ticks the result returns to 2.`:
          c==="-"?"The next command sets site 2 to zero. The right side of the row still carries the input history.":
          q?"A one ends the program. Sites 0 and 1 will show 01 on the next tick.":
          i===code.length?"The final test sees zero. Watch the row enter a set that stays silent forever.":"A zero continues to the next instruction 100 ticks later.";
        events.push(point(sim,t,op?-5:2,op?8:1,op?[0,7]:[0],i,label,info,op?"Input · register":"Register"));
      }
    }
    if(recall){
      bank=data.addresses.map((site,k)=>{
        const bit=sim.cell(300,site);
        check(bit===(k>>(a+2*b)&1));
        return {site,bit};
      });
      const {site,bit}=bank[g];
      check(!sim.cell(300,2));
      events.push(point(sim,300,site,1,[0],"Save","Register cleared",
        `Site 2 is zero for all four inputs. Site ${site} now holds ${GATES[g].name} = ${bit}. ${p.flip?"The comparison inverts just this cell now.":"All 16 cells below were blank at the start."}`,"Saved bit"));
    }
  }
  if(count){
    check((first!==null)===!!((g>>(a+2*b)&1)^p.flip));
    if(tail>events.at(-1).tick&&tail<end)events.push(point(sim,tail,0,3,[0,1],"Loop","Switch to 6 + 4",
      `After ${count} ordinary four-tick passes, the left edge alternates six and four ticks. A report requires exactly 01 at the two marked sites.`,"Detector"));
  }
  const last=first!==null?point(sim,end,0,2,[0,1],"Hit","First report",
    `The pair 01 first appears here. All ${end} earlier ticks were checked.`,"Detector"):
    point(sim,end,1,13,[0],"Safe","Silent forever",
    "At the start of a ten-tick cycle these thirteen bits belong to a closed set. No higher bits can cause a later report.","Site 1");
  if(events.at(-1)?.tick===end)events.pop();
  events.push(last);
  const trace=finish(sim,p,events,{span:86,first,locked,edit,comparison:end,bank,writes,count});
  const regions=trace.regions;
  trace.regions=t=>[[0,2,"pulse"],...regions(t)];
  return trace;
}


export function reload(p){
  const single=p.mode==="reload";
  if(single&&!/^[0-9a-f]$/i.test(p.word))throw Error("Choose one gate from 0 through F.");
  const abc=p.state.toString(2).padStart(3,"0");
  const tasks=single?[p.word+abc.slice(0,2),abc[2]]:p.word.split("/");
  if(tasks.length>12||tasks.filter(k=>k.length>1).length>3||
     tasks.some(k=>!/^([0-9a-f][01]{2}|[01?-])$/i.test(k)))
    throw Error("Use up to 12 steps separated by /. Use up to three loads like 811. Other steps accept 0, 1, ? and −.");
  const commands=tasks.flatMap(k=>k.length===1?program(k):
    [...data.rinse,...program(k.slice(1)+"-"),...data.routes[parseInt(k[0],16)]]).concat(data.final);
  const tail=cost(commands),seed=compile(commands,data.initial,tail+600);
  const sim=packedOrbit(seed,tail,-550,700),events=[],log=[];
  const {first,locked}=detector(sim,tail),end=first??locked;
  let t=0,bank=null;
  function put(x,n,taps,id,label,info,role){
    const e=point(sim,t,x,n,taps,id,label,info,role);
    events.push(e);return e;
  }
  for(let i=0;i<=tasks.length&&t<=end;i++){
    const k=tasks[i]??"?",q=sim.cell(t,2);
    log.push({t,k,q});
    if(k.length===1){
      const op="01".includes(k),v=op?1-(q&+k):0;
      if(op)check(sim.cell(t,-5)===+k);
      const loaded=tasks[i-1]?.length===3;
      const title=op?loaded?"Use the saved bit":"NAND with "+k:k==="-"?"Clear the register":i===tasks.length?"Final test":"Test the bit";
      const info=op?`${loaded?"The selected gate result is back at site 2. ":""}NAND(${q}, ${k}) will write ${v} there after 100 ticks.`:
        k==="-"?"The next command writes a zero.":q?"A one here will trigger a report on the very next tick.":
        i===tasks.length?"The last test sees zero. The next 60 ticks establish permanent silence.":"Zero means continue to the next command.";
      put(op?-5:2,op?8:1,op?[7,0]:[0],i,title,info,op?"Register · C":"Register");
      if(k==="?"&&q){check(first===t+1);break;}
      if(i<tasks.length)check(sim.cell(t+100,2)===v);
      t+=100;
      continue;
    }
    const g=parseInt(k[0],16),a=+k[1],b=+k[2],v=(g>>(a+2*b))&1;
    put(2,8,[0],"Set","Prepare the register",
      `A long pulse prepares the same local register for ${GATES[g].name}, regardless of the old contents. The higher bits still evolve.`,"Old register");
    t+=2394;
    check(put(-5,8,[0,7],"A","First NAND","The first input is at −5. The prepared register at 2 holds one.","A · register").value===a+"1");
    t+=100;
    check(put(-5,8,[0,7],"B","Second NAND","The second input meets the complement of A on the same pair of sites.","B · register").value===String(b)+(1-a));
    t+=100;
    check(+put(2,1,[0],"Q","Clear next","The NAND result is in the register. A clear will remove it from site 2.","Register").value===1-((1-a)&b));
    t+=100;
    const sites=data.loadSites.map((site,u)=>{
      const bit=sim.cell(t,site);
      check(bit===(u>>(a+2*b)&1));
      return {site,bit};
    });
    check(!sim.cell(t,2));
    if(single)bank=sites;
    const pos=sites[g].site;
    put(pos,1,[0],"Save","Read after clear",
      `Site 2 is zero. The chosen answer ${GATES[g].name}(${a}, ${b}) = ${v} is at site ${pos}. The decoder has 206 ticks to bring it back.`,"Saved bit");
    t+=206;
    check(sim.cell(t,2)===v);
  }
  t=end;
  if(first!==null)put(0,2,[0,1],"Hit","First report","This is the first 01 at the detector since tick zero.","Detector");
  else put(1,13,[0],"Safe","Silent forever","The low thirteen bits are in the closed set. The proof covers all possible later high bits.","Site 1");
  return finish(sim,p,events,{span:82,lead:tasks[0].length===3?2350:0,log,bank,first,locked});
}
