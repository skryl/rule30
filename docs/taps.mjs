import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {compassTripSeed} from "./compass_trip.mjs";
import {compassPhaseSeed} from "./compass_phase.mjs";

const little=v=>[...v.toString(2)].reverse().join("");
const number=s=>parseInt([...s].reverse().join(""),2);

export function phase(p){
  if(!/^(?:1[2-9]|[2-9]\d)$/.test(p.word))throw Error("Use 12–99 samples.");
  const n=+p.word,t=10*n-6,seed=compassPhaseSeed(p.state),events=[];
  const sim=packedOrbit(seed,t,-360,860),other=packedOrbit(compassPhaseSeed(1-p.state),t,-360,860);
  events.push(point(sim,0,202,1,[0],"B","Input cell",
    "The comparison changes just this one cell of the initial row. The backgrounds on both sides have period 101.","Bit"));
  const signs=[];
  for(let i=0;i<n;i++){
    const u=4+10*i,x=202+i,b=sim.cell(u,x),v=other.cell(u,x);
    const kind=b===v?"Same value":b===p.state?"Copy":"Complement";
    signs.push(kind);
    if(i>=11){
      check(signs.slice(-12).includes("Copy")&&signs.slice(-12).includes("Complement"));
      check(signs.slice(-10).some(v=>v!=="Same value"));
    }
    events.push(point(sim,u,x,1,[0],i,kind,
      `Site ${x} holds ${b}. The other initial bit would give ${v} here. Within any twelve samples there is a copy and a complement.`,"Read"));
  }
  return finish(sim,p,events,{span:116,signs});
}

export function trip(p){
  if(!/^[0-5][01SI](\/[0-5][01SI]){0,2}$/.test(p.word))throw Error("Try 0I/1S or three commands. Each needs a distance digit 0–5 and S, I, 0 or 1.");
  const slots=p.word.split("/").map(([n,o])=>[+n,o]);
  const end=slots.reduce((a,[n])=>a+6940+2020*n,0);
  const seed=compassTripSeed(p.state,slots),edit=[0,149];
  const sim=packedOrbit(seed,end,-520,1260,p.flip?new Map([edit]):undefined),events=[];
  const put=(...args)=>events.push(point(sim,...args));
  let t=0,b=p.state^Number(p.flip);
  put(0,149,1,[0],"B","Start at site 149",
    "The commands lie to the left. The initial bit at 149 chooses the path. The proof allows any continuation to the right.","Input");
  slots.forEach(([n,op],j)=>{
    const id=j+1,point1=t+1769+820*n,front=-121+82*n,point2=t+4080+1050*n,site=109+105*n;
    const next=t+6940+2020*n;
    check(sim.cell(point1,front)===1-b&&sim.cell(point2,site)===b);
    put(point1,front,1,[0],"M"+id,"Find the moving marker",
      `The distance of the signal encodes the bit. This cell carries the complement of ${b}.`,"Marker");
    put(point2-1,site-1,3,[0,1,2],"G"+id,"Three cells enter a gate",
      "The neighbors read one, zero and the complement of the input. Rule 30 takes one tick to recover the input.","Cells");
    put(point2,site,1,[0],"D"+id,"Recover the original value",
      `Site ${site} now holds ${b}. The next portion of the trajectory sends it back to 149.`,"Recovered");
    put(next-1,148,3,[0,1,2],"C"+id,"Apply "+op,
      "The left two bits carry the command. The third bit is the returning value.","Command");
    b=op==="S"?b:op==="I"?1-b:+op;
    check(sim.cell(next,149)===b);
    put(next,149,1,[0],"R"+id,"Return to site 149",
      `The updated value ${b} has returned to its starting address after ${next-t} ticks.`,"Result");
    t=next;
  });
  return finish(sim,p,events,{span:104,edit,comparison:events[3].tick});
}

function periodic(input,n,sample){
  let [c,r,pos,high]=sample?[0x2ffadff5bff09dn,0x10002000e02n,24n,53n]:[11775n,4096n,8n,14n];
  const bits=new Uint8Array(n);
  for(let i=n-1;i>=0;i--){
    bits[i]=Number(c>>pos&1n);
    [c,r]=[((c>>1n)|((c&1n)<<high))^(c|r),c];
  }
  return row(bits.join("")+little(input),1-n);
}

export function cues(p){
  if(!/^[01]{2}$/.test(p.word))throw Error("Enter two input bits. Try 11 or 01.");
  const [a,b]=Array.from(p.word,Number);
  const seed=periodic(0x7846|((1-a)<<8)|((1-b)<<9)|(1<<16),740,false);
  const sim=packedOrbit(seed,130,-520,580),events=[];
  events.push(point(sim,0,9,2,[0,1],"In","Two command cells",
    "These two sites hold the complements of A and B. They supply both inputs at the first cue.","Cells"));
  for(let t=1;t<130&&events.length<8;t++){
    const code=number(sim.read(t,1,8));
    if(code!==45&&code!==234)continue;
    const x=sim.cell(t,8),y=1-sim.cell(t,10),k=events.length;
    if(k===1)check(x===a&&y===b);
    else check(x===(k===2?1-(a&b):1-Number(events.at(-1).value))&&x===y);
    const e=point(sim,t,1,10,[7,9],k,`NAND(${x}, ${y})`,
      "Site 8 holds the state. The complement of site 10 is the next gate input. Their NAND arrives at the following cue.","Current");
    e.value=String(x);events.push(e);
  }
  check(events.length===8&&+events[2].value===1-(a&b));
  return finish(sim,p,events,{span:90});
}

export function sampler(p){
  if(!/^[01]{3}$/.test(p.word))throw Error("Enter three input bits. Try 110 or 000.");
  const [a,b,c]=Array.from(p.word,Number),end=30+54*8,edit=[54,7];
  const seed=periodic(0xf3b42f1a8n|(BigInt(a)<<6n)|(BigInt(b)<<11n)|(BigInt(c)<<30n)|(1n<<113n),end+601,true);
  const sim=packedOrbit(seed,end,-520,580,p.flip?new Map([edit]):undefined),events=[];
  const put=(...args)=>events.push(point(sim,...args));
  put(0,7,25,[0,5,24],"In","Load three independent bits",
    "The state and the first two operands start at sites 7, 12 and 31. Later operands come from the evolving row.","Input");
  for(let i=0;i<8;i++){
    const s=30+54*i,v=sim.cell(s,7),w=sim.cell(s+19,10),out=1-(v|w);
    const changed=p.flip&&!i,stored=changed?1-out:out;
    check(v===sim.cell(s,9)&&(!i?v===a&&w===b:i!==1||w===c));
    check(sim.cell(s+22,7)===out&&sim.cell(s+24,7)===out&&sim.cell(s+54,7)===stored);
    put(s,7,3,[0,2],"R"+(i+1),"Two copies of the register",
      "Sites 7 and 9 agree at the start of every round. The register stays at the same address.","Pair");
    put(s+19,10,1,[0],"A"+(i+1),"Read one operand",
      `Site 10 supplies ${w} to NOR(${v}, ${w}). `+(i<2?"The initial row sets this input directly.":"This value depends on the evolving cells."),"Operand");
    for(let j=0;j<54;j++){
      const hit=sim.read(s+j,1,8)==="01010111";
      check(hit===!!((j===22&&out)||(j===37&&!stored)||(j===52&&stored)));
      if(j===22)put(s+j,7,1,[0],"N"+(i+1),`NOR(${v}, ${w}) = ${out}`,
        hit?"The detector at sites 1–8 fires immediately for a one.":"A zero delays the detector pulse.","Gate");
      if(j===24)put(s+j,7,1,[0],"W"+(i+1),changed?"Flip the first answer":"Store the answer",
        (changed?"Right after this sample the comparison changes "+out+" to "+stored+". ":"")+"The stored value controls the next pulse and register.","Stored");
      if(hit&&j>24)put(s+j,1,8,[0,1,2,3,4,5,6,7],"P"+(i+1),"Detector pulse at +"+j,
        "The same eight cells show 01010111. A pulse at +37 means zero and a pulse at +52 means one.","Pulse");
    }
  }
  put(end,7,3,[0,2],"R9","Ready for another sample",
    "Eight rounds fit in this replay. The same rule keeps sampling every 54 ticks indefinitely.","Pair");
  return finish(sim,p,events,{span:92,edit,comparison:108});
}
