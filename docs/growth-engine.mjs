// Local samples come from one Rule 30 trajectory for each seed. The
// descriptions of computed values and the checks do not drive the evolution.
import {GATES,row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {bankReplay} from "./collision-bank.mjs";
import {rayOrbit} from "./ray.mjs";
import {retainedReplay} from "./retained.mjs";
import {rotatingRoute} from "./rotating-loop.mjs";
import {groundTape,transfer} from "./memory-data.mjs";
import * as data from "./growth-data.mjs";

export const growth={
  grow:["Growing word","1023","Digits",8,7],
  append:["Growing archive","1_0","Symbols",0],
  retain:["Retained pair","10000","AXYTR",0],
  fuse:["Computed enable","000/001/010/111","Triples",0],
  marker:["Distant switch","1","Bit",0],
  capture:["Capture a match","10","Target",4,0],
  edge:["Gate on the edge","7","Hex gate",4,3],
  sweeps:["Three sweeps","1010/1001/0110","Data / A / B",0],
  dispatch:["NAND dispatch","01/11/00/10","Pairs",2,1],
  twice:["Two writes","11/10/00/01","Pairs",2,1],
  wave:["Early or late","01","Next pair",2,0],
  dual:["Two selectors","011/100/101","Triples",4,3],
  rotor:["Overlapping banks","00110","ASXYT",0],
  tables:["Table to address","01/01/10/010010","Program",0],
  trip:["Round trip","0","Distance",2,1],
  balance:["Zero alarm","+-","Signs",0],
};
export const diagnostics=["retain","fuse","append","marker","capture","edge","sweeps","dispatch","twice","wave","dual","rotor"];
const reverse=s=>[...s].reverse().join("");
const bits=(v,n)=>v.toString(2).padStart(n,"0");
const changes=(p,edit)=>p.flip?new Map([edit]):undefined;
const requireMatch=ok=>{if(!ok)throw Error("The orbit failed its physical readback check.");};
const fields=(word,n,limit)=>{
  const parts=word.split("/");
  if(parts.length<1||parts.length>limit||parts.some(s=>s.length!==n||/[^01]/.test(s)))
    throw Error(`Use one to ${limit} groups of ${n} bits, separated by /.`);
  return parts;
};

function grow(p) {
  if(!/^[0-3]{1,12}$/.test(p.word))throw Error("Enter 1 to 12 digits from 0 through 3.");
  const initial=p.word+"3"+"0".repeat((19-p.word.length)%7)+"1";
  // Invert one carrier layer per two-bit digit. Only the seed is compiled.
  const patch=Uint8Array.from(data.base.repeat(initial.length),Number);
  for(const d of reverse(initial)){
    let q=+d;
    for(let i=0;i<patch.length;i++){
      const bit=patch[i];
      patch[i]=q&1;
      q=2*(bit^!!q)+(q>>1);
    }
  }
  const seed=row(patch.reverse().join(""),1-patch.length,data.base);
  const sim=packedOrbit(seed,initial.length+5*p.state-1,-550,550);
  const events=[],scans=[],perm=["0321","1230","3210","3210"];
  const start=point(sim,0,-1,2,[0,1],"Seed","Input pair",
    `The first two cells give digit ${initial[0]}. Watch the rows below start one tick apart. Pass ${p.state} starts at tick ${p.state}.`,"High · low");
  if(p.state)events.push(start);
  for(let n=0;n<=p.state;n++){
    const digits=[],old=scans[n-1];
    for(let i=0;i<initial.length+4*n;i++){
      const tick=n+i,site=n-i-1,raw=sim.read(tick,site,2);
      const value=parseInt(raw,2),carry=i?digits.at(-1):0;
      const extra=n>0&&i>=old.length;
      const expected=!n?initial[i]:extra?"3122"[i-old.length]:perm[carry][old[i]];
      requireMatch(value===+expected);
      const info=!n?i<p.word.length?"A pair of physical bits gives one input digit.":"This is part of the delimiter and padding.":
        extra?"Four fresh digits come from the periodic background. They enter the next scan just like the old digits.":
        `Old digit ${old[i]} with carry ${carry} gives ${value}. That output becomes the next carry.`;
      if(n===p.state){
        events.push(point(sim,tick,site,2,[0,1],"D"+i,`Digit ${i} = ${value}`,info,"High · low"));
      }
      digits.push(value);
    }
    scans.push(digits.join(""));
  }
  return finish(sim,p,events,{span:78,scans,pauseAtSamples:55,
    center:t=>t<p.state?0:2*p.state-t-1});
}

function edge(p) {
  if(!/^[0-9A-F]$/.test(p.word))throw Error("Choose one hex digit from 0 to F.");
  const a=p.state>>1,b=p.state&1,g=parseInt(p.word,16),op=GATES[g];
  const left=Array.from({length:14},(_,i)=>(0x2987>>((22+i)%14))&1).join("");
  const seed=row(bits(data.gates[g]|a<<4|b<<5,22),-21,left);
  const edit=[17,-14],sim=packedOrbit(seed,42,-550,550,changes(p,edit));
  const events=[point(sim,0,-21,22,[17,16],"AB",op.name,
    `Opcode ${p.word} computes ${op.formula}. A is at site −4 and B at −5. Only these two sites vary within each gate.`,"A · B")];
  const blocks=[];
  for(let n=0;n<=6;n++){
    const t=12+5*n,x=-11-3*n;
    const before=point(sim,t-1,x+1,2,[0],"¬"+n,"First digit",
      "The first high bit carries the complement of the answer. Read the next pair one site left and one tick later.","Complement");
    const e=point(sim,t,x,2,[0],"R"+n,"Report "+n,
      n===1&&p.flip?"After this sample the diagnostic reverses just the high bit. Check the next report.":
      n>1&&p.flip?"The changed result now controls every later report.":"This is the result. Its high bit determines the pattern of the next block for every incoming carry.","Answer");
    requireMatch(+e.value===(((g>>(a+2*b))&1)^Number(p.flip&&n>1))&&before.value!==e.value);
    blocks.push([t,x,before.value,e.value]);
    events.push(before,e);
  }
  return finish(sim,p,events,{span:74,blocks,edit,comparison:22});
}

function packetSeed(items,initial){
  const code=items.slice().reverse().map(w=>data.pairPackets[parseInt(w,2)]).join("");
  return row(code+initial+"001",-code.length,reverse(data.pairPackets[2]));
}

function sweeps(p){
  const [d,a,b,...extra]=p.word.split("/");
  if(extra.length||!/^[01]{1,6}$/.test(d)||[a,b].some(x=>!x||x.length!==d.length||/[^01]/.test(x)))
    throw Error("Use three binary strings of equal length, up to six bits each.");
  const ops=[...d].flatMap((y,i)=>[a[i]+"0",y+(1-b[i]),"00"]);
  const edit=[472,-245],seed=packetSeed(ops,1);
  const sim=packedOrbit(seed,312*(ops.length-2)+180,-seed.data.length-500,520,changes(p,edit));
  const events=[point(sim,0,0,4,[0],"Start","Selector",
    "The patch contains three packets for each data bit. The ordinary orbit will load each bit, use two masks and restore the bit.")];
  const slots=[];
  for(let k=0;k<d.length;k++){
    const j=3*k+1,t=312*j,x=-466*j-251;
    const sample=(dt,len,taps,id,label,info,role)=>{
      const e=point(sim,t+dt,x+dt+t,len,taps,id+k,label,info,role);events.push(e);return e;
    };
    const old=sample(155,1,[0],"D","Original bit",`Slot ${k} occupies the moving site t − ${-x}. Follow that same site through three writes.`);
    const first=sample(160,1,[0],"F","First write",
      p.flip&&!k?"The comparison flips this one result after the sample.":"The first mask toggles the original bit wherever A is 1.");
    const donor=sample(174,4,[0,3],"C","Reread and control",
      "The first tap is the complement of the stored value. The second tap gives the next mask bit.","¬F · B");
    const second=sample(179,1,[0],"G","Second write","The earlier result and the second mask combine by XOR on the same storage path.");
    const third=sample(180,1,[0],"R","Third write",
      p.flip?"This is a diagnostic orbit. The restoration identity applies to the ordinary orbit.":"The final write restores the input. The next slot has its own two mask bits.");
    const test=p.flip&&!k;
    if(!p.flip||!k)requireMatch(old.value===d[k]&&+first.value===(d[k]^a[k])&&
      donor.value===String(1^first.value^test)+b[k]&&+second.value===(first.value^test^b[k]));
    if(!p.flip)requireMatch(third.value===old.value);
    slots.push([old,first,second,third]);
    // A change can disturb later packets. Show exactly the portion certified
    // by the single-site comparison instead of extrapolating the mask law.
    if(p.flip)break;
  }
  return finish(sim,p,events,{span:80,edit,comparison:491,slots});
}

function dispatch(p){
  const pairs=fields(p.word,2,6),seed=packetSeed(pairs,p.state);
  const edit=[37,-18],sim=packedOrbit(seed,312*pairs.length,-seed.data.length-500,560,changes(p,edit));
  const events=[point(sim,0,0,4,[0],"Start","Incoming bit","A four-cell packet carries the initial bit. Each later packet gets its own command pair.")];
  pairs.forEach((pair,i)=>{
    const t=312*i,x=-154*i;
    const copy=point(sim,t+37,x-18,1,[0],"X"+i,"Second NOR",
      p.flip&&!i?"The diagnostic flips this NOR output just after it is read.":"Two NOR operations have copied the incoming bit. It chooses the command to toggle.");
    const load=point(sim,t+155,x-96,28,[0,27],"P"+i,"Original pair",
      "These commands, 27 sites apart, supply the two independent payload bits.","Y · Z");
    const write=point(sim,t+160,x-91,28,[0,27],"W"+i,"Routed write",
      "A 0 toggles the left command. A 1 toggles the right. The payload of the next packet stays intact.","Left · right");
    const ack=point(sim,t+312,x-154,4,[0],"G"+i,"NAND result",
      "NAND of the selector and the original left command becomes the input to the next round.");
    const q=copy.value^(p.flip&&!i);
    requireMatch(load.value===pair&&write.value===`${pair[0]^1^q}${pair[1]^q}`&&+ack.value===1-(q&pair[0]));
    events.push(copy,load,write,ack);
  });
  return finish(sim,p,events,{span:84,edit,comparison:160});
}


// Invert each instruction on the left, from its known command toward
// decreasing sites. Only the cone used by the player needs to be synthesized.
function tapePrefix(tape,pairs,commands,width,ticks){
  const mask=(1n<<BigInt(2*ticks))-1n;
  for(const pair of pairs.slice().reverse()){
    const cmd=BigInt("0x"+commands[parseInt(pair,2)]);
    let state=cmd,prefix="";
    for(let j=tape.length-1;j>=0;j--){
      let y=state<<1n;
      for(let i=0;i<ticks;i++)y^=(y>>1n)|(y>>2n);
      const bit=Number(y&1n)^tape[j];
      prefix=bit+prefix;
      state=((state<<1n)|BigInt(bit))&mask;
    }
    tape=prefix+reverse(bits(cmd,width));
  }
  return tape;
}
function twice(p){
  const pairs=fields(p.word,2,5),left=tapePrefix(groundTape,pairs,data.twice,105,70);
  const seed=row(left+"0111"+p.state+"1",-left.length);
  const edit=[35,-20],sim=packedOrbit(seed,70*pairs.length,-left.length,540,changes(p,edit));
  const events=[point(sim,0,0,6,[4],"Start","Sender","The high data bit V controls the first write. Both destination bits have already been encoded.","V")];
  pairs.forEach((pair,k)=>{
    const t=70*k,x=-35*k,v=+events.at(-1).value;
    const load=point(sim,t+27,x-32,6,[0,4],"P"+k,"Preload",
      "These sites move right one step per tick. The next two writes stay on exactly these paths.","A · B");
    const first=point(sim,t+35,x-24,6,[0,4],"H"+k,"High write",
      `The high bit D is B XOR V = ${pair[1]} XOR ${v}. ${p.flip&&!k?"After this sample the diagnostic flips D.":"The low bit still holds A."}`,"A · D");
    const second=point(sim,t+43,x-16,6,[0,4],"L"+k,"Low write",
      "The low bit C becomes A XOR D. The high bit keeps the previous write.","C · D");
    const out=point(sim,t+70,x-35,6,[4],"V"+k,"Next sender",
      "NAND uses the low bit of the second write and the high bit of the first. The answer drives the next pair.","NAND");
    const d=pair[1]^v,c=d^(p.flip&&!k);
    requireMatch(load.value===pair&&first.value===pair[0]+d&&second.value===String(pair[0]^c)+c&&
      +out.value===1-((pair[0]^c)&c));
    events.push(load,first,second,out);
  });
  return finish(sim,p,events,{span:82,edit,comparison:43});
}

function wave(p){
  fields(p.word,2,1);
  const base=reverse(data.waveLeft.repeat(58).slice(0,800));
  const left=tapePrefix(base,[p.state+"1",p.word],data.wave,80,50);
  const seed=row(left+"111111",-left.length);
  const edit=[23,-7],sim=packedOrbit(seed,100,-580,540,changes(p,edit)),events=[];
  for(const k of [0,1]){
    const t=50*k,x=-30*k;
    events.push(point(sim,t,x-34,40,[0,4,34,38],"P"+k,k?"Next preload":"Input pairs",
      "The left two taps are the destination. The right two are controls. Both destination bits will be read twice.","AB · UV"));
    events.push(point(sim,t+15,x-19,6,[0,4],"E"+k,"Early write",
      k?p.state?"The late bit from the previous pair cannot affect this first high write.":"The previous late bit already controls the high bit here.":
      "The low bit becomes NOT A. The high bit becomes B XOR U. The second control V has no effect yet.","Low · high"));
    events.push(point(sim,t+18,x-4,1,[0],"C"+k,"Control site",
      "For U = 1 this site carries V to the late write. Both ordinary inputs to the first pair are 1."));
    events.push(point(sim,t+23,x-11,6,[0,4],"L"+k,"Late write",
      k?p.state?"The stored selector delays the effect until this high write.":"The high bit no longer differs. The low bit still records the earlier change.":
      p.flip?"Immediately after sampling, only the high result at site −7 flips.":"The high result goes to a new pair. The selector in the first preload decides when it will matter.","Low · high"));
  }
  events.push(point(sim,100,-60,6,[0,4],"Out","Next controls",
    "Both bits are available to another receiver on the untouched remainder of the tape.","U · V"));
  return finish(sim,p,events,{span:76,edit,comparison:p.state?73:65});
}

// A turn consumes 19 cells and takes 13 ticks. Once all 26 inverse
// bits agree with the period, the remaining earlier sites agree as well.
function dualPrefix(program){
  const ground=data.dualDock+transfer.left.repeat(4);
  let tail="";
  function prepend(q){
    if(q===data.dualClock&&!tail)return;
    let word=bits(q,19),end=19;
    for(let i=0;i<ground.length-19;i++){
      let y=q<<1;
      for(let k=0;k<13;k++)y^=(y>>>1)|(y>>>2);
      const bit=(y&1)^(i<tail.length?tail[i]:ground[i]);
      q=((q<<1)|bit)&0x3ffffff;
      word+=bit;
      if(bit!==+ground[i+19])end=i+20;
      if(i>=tail.length&&i+20>=end+26){tail=word.slice(0,end);return;}
    }
    throw Error("The prefix failed to synchronize.");
  }
  for(const cmd of program.slice().reverse()){
    const [q,r,a]=data.dualCode[parseInt(cmd,2)];
    for(let k=0;k<47;k++)prepend(data.dualClock);
    prepend(data.dualAdjust[a]);
    for(let k=0;k<46;k++)prepend(data.dualClock);
    prepend(r);prepend(q);
  }
  for(let i=0;i<32;i++)prepend(data.dualClock);
  const length=272+12238*Math.max(0,Math.ceil((tail.length-272)/12238));
  return reverse(tail+ground.slice(tail.length,length));
}

function dual(p){
  const commands=fields(p.word,3,4),left=dualPrefix(commands),input=[...data.dualData];
  input[21]=p.state>>1;input[32]=p.state&1;
  const seed=row(left+input.join(""),-left.length,transfer.left);
  const edit=[474,-143],sim=packedOrbit(seed,420+1248*commands.length,-3500,580,changes(p,edit));
  const events=[point(sim,0,21,12,[0,11],"Start","NAND inputs",
    "The two input sites choose the first address via NAND. The separate instruction tape stays unchanged when these bits change.","X · Y")];
  let g=1-(input[21]&input[32]);
  commands.forEach((cmd,k)=>{
    const t=416+1248*k,x=-192-576*k;
    const add=(dt,dx,len,taps,id,label,info,role)=>{
      const e=point(sim,t+dt,x+dx,len,taps,id+k,label,info,role);events.push(e);return e;
    };
    const pre=add(0,-9,7,[0,4,6],"P","Three inputs","Each address has two initial data bits and a fresh second selector.","A · B · C");
    const select=add(4,72,1,[0],"G","First selector",
      k?"This is the low result from the preceding second write.":"NAND of the two initial inputs is ready.","G");
    const first=add(58,49,7,[0,4],"F","First pair",
      `G = ${g} flips the ${g?"high":"low"} bit. ${p.flip&&!k?"The diagnostic now flips the low result.":"These two results feed the next tick."}`,"Low · high");
    const second=add(59,50,5,[0,4],"S","Second pair",
      `C = ${cmd[2]} flips the ${+cmd[2]?"high":"low"} bit. The new low bit sets the next G.`,"Low · high");
    const lo=cmd[0]^1^g,hi=cmd[1]^g;
    requireMatch(pre.value===cmd&&+select.value===g&&first.value===String(lo)+hi&&
      second.value===String(lo^(p.flip&&!k)^1^cmd[2])+(hi^cmd[2]));
    g=+second.value[0];
  });
  const t=420+1248*commands.length,x=-120-576*commands.length;
  const last=point(sim,t,x,1,[0],"Out","Next selector",
    "The low bit arrives 1,189 ticks after the second write. The next instruction could use it as its first address.","G");
  requireMatch(+last.value===g);events.push(last);
  return finish(sim,p,events,{span:74,edit,comparison:475});
}

function rotor(p){
  const edit=[1755,1755],route=rotatingRoute(p.word,2,p.flip);
  // Include the entire camera field and its causal cone. The independent
  // ring calculation supplies times and cross-checks each bank reading.
  const {seed,end}=route.sim;
  const sim=packedOrbit(seed,end,-550,end+550,changes(p,edit)),events=[];
  events.push(point(sim,0,-4,8,[4,3,2,1,0],"Start","Five inputs",
    "Read from right to left. The repeating material to the right supplies the clock. The banks overlap within eight cells.","A S X Y T"));
  for(const [i,e] of route.events.entries()){
    const bank=(t,j,id,label,info,raw)=>{
      const s=point(sim,t,t+j-4,5,[3,2,1],id+i,label,info,"S · X Y");
      requireMatch(reverse(s.raw)===raw);events.push(s);
    };
    bank(e.t,1,"M","Middle bank",
      e.changed?"The diagnostic changes S immediately after sampling. The other address will receive the write.":
      "S selects which bit to flip. A 0 chooses X and a 1 chooses Y.",e.before);
    bank(e.tx,1,"W","Middle write",
      `The new X is ${e.sent}. That bit becomes the next bank’s address after 6,355 ticks.`,e.after);
    bank(e.rx,0,"A","Last address",
      `The receiving bank now uses S = ${e.address} to select ${e.address?"Y":"X"}. Operations on other banks overlapped this trip.`,e.next);
    bank(e.write,0,"R","Last write",
      `The selected cell toggles. Its old value ${e.data} is also XORed into the target at the left end of the packet.`,e.out);
  }
  events.sort((a,b)=>a.tick-b.tick);
  return finish(sim,p,events,{span:72,edit,comparison:8190,center:t=>t});
}


function tables(p){
  const [flags,source,table,memory,...extra]=p.word.split("/");
  if(extra.length||!/^[01]{1,3}$/.test(flags)||!/^[01]+$/.test(source)||source.length!==flags.length||
    !/^[01]{2}$/.test(table)||!/^[01]{2,10}$/.test(memory)||memory.length!==4*flags.length-2)
    throw Error("Use 1–3 flags, as many source bits, two table bits, then 2, 6 or 10 final bits respectively.");
  const {sim,report,events:steps,requestStart}=bankReplay({flags,source,tables:[table],data:memory});
  const events=[point(sim,0,requestStart+292,16,[12],"Start","Request flags",
    "A set flag launches a request. The first active request chooses a bit from the first array. Here is the header of request 0.","First flag")];
  if(report){
    for(const [i,e] of steps.entries()){
      const reading=point(sim,e.tick,e.site,16,[9],"T"+i,e.label,
        ["The first active flag has selected this value from the source.",
         "That value selects the low or high entry of the two-bit table.",
         "The table answer sets the delay of the first packet.",
         "A second delay preserves the answer and changes the landing point.",
         "The landing point chooses an address in a separate array. The detector is still waiting."][i]);
      requireMatch(+reading.value===e.bit);
      events.push(reading);
    }
    const {tick,address}=report;
    events.push(point(sim,tick,-110,9,[0,8],"Hit","Address "+address,
      `The marker at fixed sites 12 to 27 appears here for the first time. Site −110 carries data[${address}] and site −102 its complement.`,"Bit · inverse"));
    events.push(point(sim,tick+82,-21,3,[1],"NOR","Gate input",
      "With a high left neighbor and zero on the right, the middle bit reaches a NOT gate."));
    events.push(point(sim,tick+83,-20,1,[0],"Out","Inverted answer",
      "The original memory value has now been consumed by another gate."));
  }else{
    events.push(point(sim,sim.end,12,16,[],"End","Quiet receiver",
      "All flags are zero. The detector has stayed silent at every tick. Lean proves there can be no later report.","No marker"));
  }
  return finish(sim,p,events,{span:90,report});
}

function trip(p){
  if(!/^[01]$/.test(p.word))throw Error("Choose distance 0 or 1.");
  const n=+p.word,s=1074*n+2275,k=6*n+10,m=180*n+379,h=10*k+20,T=h+10*m;
  const [width,hex]=data.returns[n];
  const payload=reverse(bits(4521+4*p.state,13));
  const seed=row(bits(BigInt("0x"+hex),width)+payload,s-2-width);
  const sim=packedOrbit(seed,T+51,-560,s+580);
  const events=[point(sim,0,s-2,13,[2],"Start","Launch",
    `Site ${s} holds the input bit. Varying this one site changes the returning signal and the fixed alarm.`)];
  for(const i of [0,2,k-1]){
    events.push(point(sim,10*i+2,s-2+i,1,[0],"→"+i,"Outbound",
      "The signal moves right one cell every ten ticks. This tap shows the complement of the input.","Complement"));
  }
  for(const i of [n,Math.floor(m/3),Math.floor(2*m/3),m-1]){
    events.push(point(sim,h+10*i,6*(m-i)+1,1,[0],i===n?"Back":"←"+i,
      i===n?"Return to sender":"Inbound",i===n?`The bit has turned around. The original input is back at the very same site, ${s}.`:
      "The bit now moves six cells to the left in ten ticks. The stationary alarm is still silent."));
  }
  const hits=[],pattern="1100110000101011";
  for(let t=0;t<=sim.end;t++)if(sim.cell(t,-14)&&sim.read(t,-14,16)===pattern)hits.push(t);
  requireMatch(hits.length===4*p.state);
  for(let i=0;i<4;i++){
    const t=T+17*i,hit=hits.includes(t);
    const e=point(sim,t,-14,16,[15],"A"+i,hit?"Alarm":"Silent",
      hit?"All sixteen cells match. This same word returns every seventeen ticks, forever.":
      "The window differs from the target. There have been no matches at any tick. The proof extends the silence indefinitely.","Last site");
    requireMatch(hit===!!p.state&&+e.value===p.state);
    events.push(e);
  }
  return finish(sim,p,events,{span:78,hits});
}

function balance(p){
  if(!/^[+-]{2}$/.test(p.word))throw Error("Use two signs. Try +- or ++.");
  const [limit,hex]=data.balances[p.word];
  const seed=row(reverse(bits(BigInt("0x"+hex),2*limit+8)),-limit-6);
  const T=18873,sim=packedOrbit(seed,T+51,-550,550),events=[];
  events.push(point(sim,0,0,27,[],"Start","Header",
    "A 27-cell clock starts the run. The two signs are encoded into a program farther right. A receiver waits on the left.","Clock"));
  const hits=[];
  for(let t=0;t<=sim.end;t++){
    if(sim.cell(t,-6)||sim.read(t,-6,7)!=="0010101")continue;
    hits.push(t);
    events.push(point(sim,t,-6,8,[7],"A"+(hits.length-1),sim.cell(t,1)?"Nonzero":"Zero",
      "All seven timing bits match. The last bit distinguishes a zero sum from a nonzero sum. Every later report uses these same eight sites.","Answer"));
  }
  requireMatch(hits.length===4&&hits.every((t,i)=>t===T+17*i&&sim.cell(t,1)===+(p.word[0]===p.word[1])));
  return finish(sim,p,events,{span:76,hits,lead:T-26,center:()=>0});
}

export const builders={grow,retain,fuse,append,marker,capture,edge,sweeps,dispatch,twice,wave,dual,rotor,tables,trip,balance};


// Compact witnesses for the longer clock and array theorems.
function retain(p){
  const edit=[338,337],{sim:strip,events:visits}=retainedReplay(p.word,3,p.flip?"X":"");
  const sim=rayOrbit(strip.seed,strip.end,changes(p,edit)),events=[];
  function sample(t,raw,id,label,info,indices=[4,3,2],role="A · X Y"){
    const e=point(sim,t,t-4,5,indices,id,label,info,role);
    requireMatch(reverse(e.raw)===raw);
    events.push(e);
  }
  for(const [i,r] of visits.entries()){
    sample(r.t,r.start,"R"+i,"Read both cells",!i?"A selects X or Y. Both cells are read on the same moving paths at the start of every round.":
      "Compare these three cells to the previous write. The address and both data bits crossed the gap intact.");
    sample(r.t+94,r.early,"T"+i,"Selected read",
      "The selected bit has been added to T modulo two. The selected cell and the address have toggled.",[3,2,1],"X · Y · T");
    sample(r.t+108,r.before,"B"+i,"Second address",
      `X = ${r.address} selects ${r.address?"T":"Y"} in an overlapping bank.`,[3,2,1],"X · Y T");
    sample(r.t+240,r.after,"U"+i,"Second write",
      "The selected bit has toggled. Its old value has been added to the auxiliary bit R modulo two.",[2,1,0],"Y · T · R");
    sample(r.t+304,r.put,"P"+i,"Prepare write",
      "The high cell includes the effect of the previous low value. Compare the changed bit in the next step.");
    sample(r.t+338,r.written,"W"+i,"Stored triple",
      p.flip&&!i?"Just after the sample, site 337 flips. Look for the new X in the next read.":
      "The clock now runs for 174 more ticks. It returns all three cells to exactly these values.");
  }
  sample(1536,visits.at(-1).next,"R3","Next read","The next round begins with the complete triple again.");
  return finish(sim,p,events,{span:78,edit,comparison:512,center:t=>t-1});
}

function fuse(p){
  const items=fields(p.word,3,6);
  const patch=items.slice().reverse().map(w=>data.fusePackets[parseInt(w,2)]).join("");
  const seed=row(patch+"1001",-patch.length,reverse(data.fusePackets[0])),edit=[287,-114];
  const sim=packedOrbit(seed,324*(items.length-1)+291,-patch.length-560,560,changes(p,edit));
  const events=[point(sim,0,0,4,[0],"Start","Packet register",
    "Each packet loads three cells independently. Watch the target on the left as the two controls on the right affect it twice.")];
  for(const [i,word] of items.entries()){
    const t=324*i,ray=-498*i-404;
    const stage=(dt,len,id,label,info,taps=[0,3,4],role="Target · controls")=>{
      const e=point(sim,t+dt,t+dt+ray,len,taps,id+i,label,info,role);events.push(e);return e;
    };
    const old=stage(286,5,"D","Old triple","The three input taps are d, a, b. The first operation flips both controls.");
    const first=stage(287,9,"F","First writes",
      p.flip&&!i?"Immediately after the first write the diagnostic reverses the first control.":"Call these bits p, q, r. The target p equals d XOR NOT a. The two controls equal NOT a and NOT b.");
    const [v,q,r]=[...first.value].map(Number);const u=q^(p.flip&&!i);
    const mid=stage(289,5,"O","Controlled OR",
      "The target toggles when either control is 1. The two inner cells enable the next gate exactly when they are equal.");
    const enable=mid.raw[1]===mid.raw[2];
    const out=stage(291,1,"Y","Toffoli target",
      `The second gate is ${enable?"enabled":"disabled"}. The final target is ${v} XOR (${u} AND ${r}).`,[0],"Target");
    requireMatch(old.value===word&&mid.value===String(v^(u|r))+u+r&&enable===!(u&r)&&+out.value===(v^(u&r)));
  }
  return finish(sim,p,events,{span:80,edit,comparison:289});
}

export function appendCode(word){
  if(!/^[01_]{1,4}$/.test(word))throw Error("Use 1 to 4 symbols. Choose 0, 1 or _ for padding.");
  const code={"0":"01","1":"00","_":"11","|":"10"};
  let g=0;
  return [...word+"|"].map(c=>{
    const [a,b]=code[c],cmd=String(a^g)+(b^g)+"0";g=+a;return cmd;
  });
}

function append(p){
  const commands=appendCode(p.word),left=dualPrefix(commands),input=[...data.dualData];
  input[21]=input[32]="1";
  const seed=row(left+input.join(""),-left.length,transfer.left);
  const m=commands.length,n=32+96*m,edit=[13*n+1139,-6*n-1591+1139];
  const sim=packedOrbit(seed,13*(n+264)+1139,-6600,580,changes(p,edit));
  const events=[point(sim,0,21,12,[0,11],"Start","Fixed inputs",
    "The two NAND inputs are 1. The program to the left carries the data, padding and a single end marker.","X · Y")];
  const labels={"00":"One","01":"Zero","11":"Padding","10":"Marker"};
  const records=[];
  for(let i=0;i<m;i++){
    const t=475+1248*i,x=-142-576*i;
    const e=point(sim,t,x,5,[0,4],"P"+i,"Input record",
      i===m-1?"This marker ends the program. The next destinations get their data and controls from the fixed background.":
      "This is a programmed result. The low and high sites together distinguish a zero from a padding symbol.","Low · high");
    e.label=labels[e.value];events.push(e);records.push(e);
  }
  for(let i=0;i<3;i++){
    const a=n+132*i,t=13*a,x=-6*a;
    const [delay,ray,space]=i%2?[327,-404,17]:[1139,-1591,22];
    const start=point(sim,t+4,x+72,1,[0],"G"+i,"Next selector",
      "The last low result sets this gate. No extra input records were installed.","G");
    const first=point(sim,t+delay-1,x+ray+delay-1,space+1,[0,space],"F"+i,"New pair",
      "The first write loads two bits on fresh paths. They supply the next operation.","Low · high");
    const second=point(sim,t+delay,x+ray+delay,space+1,[0,space],"W"+i,"Fresh write",
      p.flip&&!i?"After this sample the low result changes. Compare later pairs with the ordinary run.":
      "The pair now has its second value. Its low bit controls the next allocation.","Low · high");
    const g=+start.value;
    requireMatch(first.value===String(g)+(g^(i%2))&&second.value===String(1-g)+(g^(i%2)));
    if(!p.flip)second.label="Fresh "+labels[second.value].toLowerCase();
    events.push(start,first,second);records.push(second);
    // Follow two consecutive archived records to both of their receivers.
    if(i<2){
      const u=t+delay+1411,y=x+delay+1411-(i%2?2466:3652);
      const entry=point(sim,u-1,y-1,3,[0,1,2],"I"+i,"Receiver inputs",
        `Three sites now feed the first receiver of fresh pair ${i}.`,"Left · center · right");
      const e=point(sim,u,y,1,[0],"R"+i,"Read pair "+i,
        "The low bit written 1,411 ticks earlier now appears at a separate physical gate.");
      const f=point(sim,u+416,y-192,1,[0],"S"+i,"Read it again",
        "The same bit reappears 416 ticks later, 192 sites farther left.");
      requireMatch(+e.value===(second.value[0]^(p.flip&&!i))&&e.value===f.value);
      events.push(entry,e,f);
    }
  }
  events.sort((a,b)=>a.tick-b.tick);
  return finish(sim,p,events,{span:84,edit,comparison:13*(n+132)+4,records});
}

function marker(p){
  if(!/^[01]$/.test(p.word))throw Error("Enter the moving bit, 0 or 1.");
  const seed=row("1"+reverse(bits(4521+4*(1-p.word),13)),0,data.markerTail);
  const edit=[0,-12161],sim=packedOrbit(seed,13526,-12800,1920,changes(p,edit));
  const events=[point(sim,0,-12161,1,[0],"Set","Distant switch",
    p.flip?"This is the only site cleared, just after sampling tick 0. The input near site 3 is unchanged.":
    "This switch starts high on a period-101 background. The moving register will never see a marker. Try Flip one cell.")];
  const hits=[];
  for(let t=0;t<=13500;t++){
    const x=Math.floor(t/10)-11;
    if(sim.cell(t,x)&&sim.read(t,x,12)==="101101100011")hits.push(t);
  }
  requireMatch(hits.length===+p.flip&&(!p.flip||hits[0]===13500));
  for(const i of [0,300,600,900,1200,1349]){
    const e=point(sim,10*i+2,i+1,1,[0],"B"+i,"Travel right",
      "One cell farther right every ten ticks, the same bit keeps arriving. The background ahead still moves normally.");
    requireMatch(e.value===p.word);events.push(e);
  }
  const hit=point(sim,13500,1339,12,[0,1,2],"Hit",p.flip?"Contact":"No contact",
    p.flip?"The full twelve-site word 101101100011 appears for the very first time. The carrier turns.":
    "The full twelve-site word is absent. This ordinary carrier continues to the right forever.","First three sites");
  events.push(hit);
  events.push(point(sim,13502,1351,1,[0],"B","Final forward tap",
    "The moving bit is still present in both runs at this sample."));
  const inbound=point(sim,13526,1344,13,[0],"Back",p.flip?"Inbound register":"Ordinary sample",
    p.flip?"The complementary bit is ready in a left-moving receiver. Further controls would be needed to continue its return.":
    "Without the distant change, this location has no incoming-register guarantee.");
  if(p.flip)requireMatch(+inbound.value===1-p.word);
  events.push(inbound);
  return finish(sim,p,events,{span:78,edit,comparison:13500,hits,center:t=>t===0?-12161:Math.floor(t/10)-3});
}

function capture(p){
  fields(p.word,2,1);
  const [origin,h,T,hex]=data.stations[parseInt(p.word,2)][p.state];
  const left=-T-620,seed=row(reverse(bits(BigInt("0x"+hex),origin-left+5)),left);
  const edit=[h,origin+h],sim=packedOrbit(seed,T+51,-550,origin+550,changes(p,edit));
  const visits=[],events=[],hits=[];
  for(let i=0;i<3;i++){
    const e=point(sim,i,origin+i,5,[3,1],"P"+i,"Candidate "+i,
      "These two bits come from the running source. The target fixes how many ticks later that pair is tested.","A · B");
    visits.push(e.value);events.push(e);
  }
  events.push(point(sim,h,origin+h-36,37,[36],"Test","Capture bit",
    p.flip?"The comparison flips this one bit after sampling. The rest of the row then evolves normally.":
    "The adapter captures the exposed register at the chosen time. The running source continues.","Matched"));
  for(let t=0;t<=sim.end;t++)if(!sim.cell(t,-6)&&sim.read(t,-6,8)==="00101011")hits.push(t);
  const match=visits.includes(p.word);
  requireMatch(+events.at(-1).value===+match&&hits.length===4*(match^p.flip));
  for(let i=0;i<4;i++){
    const t=T+17*i,hit=hits.includes(t);
    const e=point(sim,t,-6,8,[7],"A"+i,hit?"Alarm":"No alarm",
      "The detector tests all eight sites. Only 00101011 counts as a match. It has been watching since tick zero.","Last bit");
    events.push(e);
  }
  return finish(sim,p,events,{span:80,hits,edit,comparison:T,center:t=>Math.max(0,origin+h-t)});
}
