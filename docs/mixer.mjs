// Compile the requested commands only at tick zero. All later operands
// and both detector patterns are read from the ordinary spacetime diagram.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import data from "./observe-data.mjs";

const pairs=op=>data.pairs[op].map(BigInt);
const report=["00001","11000"];
const names={S:"Sample",E:"Emit",C:"Clear"};

export function periodic(c,q,phase,high,size){
  const bits=new Uint8Array(size);
  for(let i=0;i<size;i++){
    bits[i]=Number(c>>phase&1n);
    [c,q]=[((c>>1n)|((c&1n)<<high))^(c|q),c];
  }
  return bits;
}
function finite(program,size){
  const bits=periodic(11775n,4096n,11n,14n,size);
  for(const op of [..."P"+program+"C"].reverse()){
    const [a,b]=pairs(op==="P"?"S":op);
    for(let j=53;j>=(op==="P"?24:0);j--){
      let c=Number((a>>BigInt(j))&1n),q=Number((b>>BigInt(j))&1n);
      for(let i=0;i<size;i++){
        const v=bits[i]^(c|q);
        bits[i]=c;
        q=c;c=v;
      }
    }
  }
  return bits;
}
function cycle(size){
  const [a,b]=pairs("S"),[c,d]=pairs("E");
  return periodic(a|(c<<54n),b|(d<<54n),78n,107n,size);
}
function initial(west,x){
  return row(west.reverse().join("")+[...x.toString(2)].reverse().join(""),1-west.length);
}
function reports(sim){
  const hits=[];
  for(let t=0;t<=sim.end;t++){
    const v=report.indexOf(sim.read(t,1,5));
    if(v>=0)hits.push([t,v]);
  }
  return hits;
}

export function mixer(p){
  const loop=p.mode==="mxloop";
  if(loop&&!/^[01]{3}$/.test(p.word))throw Error("Use three input bits. Try 110 or 000.");
  if(!loop&&!/^[SEC]{1,12}\/[01]{3}$/.test(p.word))throw Error("Use 1–12 letters S, E or C, a slash and three bits. Try SECESE/110.");
  const [code,input]=loop?["SE".repeat(6),p.word]:p.word.split("/");
  const [a,b,c]=Array.from(input,Number),end=30+54*code.length+(loop?0:256);
  const west=loop?cycle(end+601):finite(code,end+601);
  const seed=initial(west,0xfc49aa8n|(BigInt(a)<<6n)|(BigInt(b)<<10n)|(BigInt(c)<<43n)|(1n<<167n));
  const edit=loop?[54,7]:undefined,sim=packedOrbit(seed,end,-520,590,p.flip?new Map([edit]):undefined);
  const events=[],steps=[],put=(...args)=>events.push(point(sim,...args));
  const hits=reports(sim),samples=[];
  let count=0;
  put(0,7,38,[0,4,37],"In","Load three physical bits",
    "Sites 7, 11 and 44 start with A, B and C. The S E loop uses A as the initial state and B and C as its first two samples.","A · B · C");
  put(30,7,3,[0,2],"V","Begin the first command",
    "The register is now visible twice, at sites 7 and 9. At each command boundary these sites agree.","Copies");
  for(let i=0;i<code.length;i++){
    const op=code[i],t=30+54*i,after=t+54,v=sim.cell(t,7),id=i+1;
    const result=sim.cell(after,7),reads=[[t,`Start ${v}`]];
    check(v===sim.cell(t,9)&&result===sim.cell(after,9)&&(i||v===a));
    if(op==="S"){
      const u=sim.cell(t+19,10),y=1-(v|u);
      samples.push(u);
      reads.push([t+19,"Operand "+u],[t+24,"NOR "+y]);
      put(t+19,10,1,[0],"U"+id,"Read the sample",
        `The bit at site 10 joins the current register ${v}.`,"Operand");
      check(sim.cell(t+24,7)===y&&result===(y^Number(!i&&p.flip)));
      put(t+24,7,1,[0],"N"+id,`NOR(${v}, ${u}) = ${y}`,
        p.flip&&!i?"The comparison flips this one result just after the tick. The second sample stays the same.":
        "The result appears at site 7. No five-cell output occurs in a sample command.","NOR");
    }else if(op==="E"){
      const [tick,z]=hits[count++];
      check(v===z&&tick===t+(v?20:17)&&result===1-v);
      reads.push([tick,`Emit ${z} · ${report[z]}`]);
      put(tick,1,5,[0,1,2,3,4],"Out"+id,`Emit ${z}, then invert`,
        `The word ${report[z]} appears at sites 1–5. ${v?"This is the later pulse for a one.":"This is the earlier pulse for a zero."}`,"Detector");
    }else check(result===0);
    put(after,7,3,[0,2],op+id,`${names[op]} leaves ${result}`,
      op==="C"?"Clear erases the register without producing either detector pattern.":
      loop&&op==="E"?"NOR followed by inversion gives OR. On the ordinary loop, a stored one can never return to zero.":
      "The two copies are ready for the next command.","Copies");
    steps.push({t,after,result,tag:id+" · "+names[op],reads});
  }
  check(hits.length===count);
  if(loop)check(samples[0]===b&&samples[1]===c&&sim.cell(246,7)===(((a|b)^Number(p.flip))|c));
  else{
    const t=30+54*code.length;
    check(!sim.cell(t+54,7));
    put(t+54,7,3,[0,2],"Off","A final clear",
      "The compiler appends this clear after the last command. It returns the driver to its silent cycle.","Copies");
    put(end,1,5,[0,1,2,3,4],"End","Watch for another pulse",
      "Neither detector has fired since the program ended. The proof covers all later ticks.","Detector");
  }
  return finish(sim,p,events,{span:96,edit,comparison:loop?84:undefined,mixer:{samples,hits,steps},
    schedule:[loop?"A latch in two instructions":"The register after each command",steps,
      loop?"S samples and writes NOR. E emits that result and inverts it. Each pair of commands stores the OR of the old bit and its sample.":
      "Select a tile to jump to the end of the command. The five-cell detector only fires during E."]});
}

export function arrival(p){
  if(!/^(?:0|[12]?\d)$/.test(p.word))throw Error("Choose a first alarm slot from 0 through 29.");
  const k=+p.word,site=data.sites[k],end=4098;
  const word=BigInt(data.arrival)^(site?1n<<BigInt(site-1):0n);
  const seed=initial(cycle(end+601),word),sim=packedOrbit(seed,end,-520,1500);
  const hits=reports(sim),first=hits.find(([,v])=>!v)[0];
  const events=[],steps=[],put=(...args)=>events.push(point(sim,...args));
  check(first===101+108*k&&hits.length===38);
  put(0,site??7,1,[0],"In",site?`Change the seed at site ${site}`:"Use the reference seed",
    site?"The controller is unchanged. Only this initial data cell differs from slot 29. No cell is edited during the run.":
    "The reference input postpones the first 00001 to slot 29. Enter an earlier slot to change just one cell of this input.","Cell");
  for(const [i,[tick,v]] of hits.entries()){
    const t=30+108*i,w=sim.cell(t,7),u=sim.cell(t+19,10),y=sim.cell(t+54,7);
    check(y===1-(w|u)&&v===y&&tick===t+(v?74:71)&&(tick<first)===!!v);
    put(t+19,10,1,[0],"S"+i,`Sample ${i} reads ${u}`,
      `The previous latch value is ${w}. The first true sample switches the detector to 00001 forever on this clock.`,"Sample");
    put(tick,1,5,[0,1,2,3,4],"E"+i,v?"Still waiting":i===k?"First 00001":"Alarm repeats",
      v?"The other pattern, 11000, appears. No earlier tick contains 00001 at these five sites.":
      i===k?"This is the first 00001 at sites 1–5. The latch will remember it on every later cycle.":
      "Exactly 108 ticks have elapsed since the previous 00001.","Detector");
    steps.push({t,after:tick,result:1-v,tag:"Slot "+i,reads:[[t+19,"Sample "+u],[tick,"Sites 1–5 · "+report[v]]]});
  }
  // The listener runs without seeing the slot, the input or the five-cell readout.
  const bits=new Uint8Array(end+1),alarms=[];
  let recent=0;
  for(let t=0;t<=end;t++){
    bits[t]=sim.cell(t,1);
    recent=(2*recent+bits[t])&63;
    if(t>=5&&recent===57)alarms.push(t);
  }
  check(alarms.length===38-k&&alarms.every((t,j)=>t===first+1+108*j));
  const tick=alarms[0],old=tick<108?0:bits[tick-108];
  check(old===0&&bits[tick]===1);
  const column={bits,first:tick,site:1,lag:108,pattern:"111001",broken:{tick,old,bit:bits[tick]}};
  put(end,1,1,[0],"Heard","Another 111001 at site 1",
    "The same column reports a high one tick after every 00001 at sites 1 through 5.","Clock");
  return finish(sim,p,events,{span:96,arrival:{hits,first,site,alarms},signal:{column},
    schedule:["Has the alarm fired?",steps,"Each tile shows whether 00001 has occurred by that slot. The observer checks every tick, including those between slots."]});
}
