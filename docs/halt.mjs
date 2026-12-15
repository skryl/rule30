// Build each patch from literal input bits. The moving reads in the
// lesson are annotations. The alarm scan has no launch time parameter.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {detector} from "./commands.mjs";
import {check} from "./readback.mjs";
import {stopWall} from "./controller-data.mjs";

const little=(v,len)=>[...v.toString(2).padStart(len,"0")].reverse().join("");
const age=w=>1+[...w].reduceRight((n,b)=>4+2*Number(b)+8*n,0);
const taps=n=>Array.from({length:n},(_,j)=>j);
const changes=(p,edit)=>p.flip&&edit?new Map([edit]):null;
function install(w,kind){
  const cycle=kind==="qcycle",guard=kind==="qsieve";
  const [base,b,prefix,n,header,zeros,width]=cycle?
    [0xabf1de4,28,0x4f6fe,19,1,16,17]:guard?
    [0x2bf1de4,26,0x7c980,19,55,10,16]:
    [0xabf1de4,28,0x1aa82,17,55,17,23];
  let x=header<<zeros;
  for(let i=0;i<1+(cycle?1:4)*age(w);i++)x^=(x>>>1)|(x>>>2);
  return row(little(base,b)+little(prefix,n)+little(x,width),1,stopWall);
}

function scan(sim,site,pattern){
  for(let t=0;t<=sim.end;t++)if(sim.read(t,site,pattern.length)===pattern)return t;
  return null;
}

function lesson(sim,p,events,edit,title,note,signal){
  events.sort((a,b)=>a.tick-b.tick);
  const stages=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,
    tag:e.id,reads:[[e.tick,e.label]],result:e.value}));
  const comparison=signal?.compareAt??events.at(-1).tick;
  return finish(sim,{...p,flip:!!(edit&&p.flip)},events,{span:100,
    edit,canFlip:!!edit,comparison,signal,schedule:[title,stages,note]});
}

export function sentry(p){
  if(!/^(?:[01]{1,2}|-)$/.test(p.word))throw Error("Enter one or two bits, or − for empty.");
  const w=p.word==="-"?"":p.word,cycle=p.mode==="qcycle",loop=w==="10";
  const next=w.slice(1)+(w[0]==="1"?(cycle?"10":"1"):"");
  const launch=w?(8*age(next)-age(w))*(cycle?1:4):null;
  const ray=cycle?57:loop?46:53;
  const edit=next&&(cycle||w!=="11"&&w.includes("1"))?[launch,launch+ray]:undefined;
  const sim=packedOrbit(install(w,p.mode),cycle?29140:18300,-520,cycle?3200:16600,changes(p,edit));
  const {first,locked}=detector(sim,0),raw=scan(sim,25,"0110");
  const end=first??locked;
  const events=[point(sim,0,cycle?64:63,cycle?2:6,taps(cycle?2:6),"Start",
    w?"Tape "+w:"Start with an empty tape",
    "The header moves one site right each tick. On a one, the first slot writes "+(cycle?"10":"1")+
    ". The second slot is marked. The detector at sites 0 and 1 is already listening.","Header")];
  if(launch!==null){
    const detail=!next?"The tape is empty. The marked slot cannot read a one.":
      cycle&&loop?"Tape 010 starts with zero. Popping it restores 10. These two commands repeat forever.":
      loop?"Tape 01 starts with zero. A later unmarked instruction will write another one.":
      w==="1"?"The first command made this one. Now the marked slot sees it at the head of "+next+".":
      "The head of "+next+" is one. This is the first marked launch.";
    events.push(point(sim,launch,launch+ray,1,[0],"Read",
      next?"Next tape "+next:"No next symbol",
      detail+(p.flip&&edit?" In this diagnostic copy the selected cell changes right after sampling.":""),
      cycle?"Head tap":loop?"Saved tap":"Data tap"));
  }
  if(cycle&&loop&&!p.flip)events.push(point(sim,2457,2457+64,2,[0,1],"Loop","The first slot returns",
    "The moving header still reads 10. The tape is back to 10 too. The next marked slot will open at tick 158,169.","Header"));
  if(!cycle&&loop&&!p.flip)events.push(point(sim,14180,14217,1,[0],"Mark","The fourth opening",
    "The first genuine mark is now too far away to cause the report at 18,260. The earlier saved tap can affect it.","Head tap"));
  check(raw!==null&&raw<end);
  events.push(point(sim,raw,25,4,taps(4),"Pulse","An ambiguous pulse",
    "Every tape in this family produces 0110. The output is a different test. Look for 01 at sites 0 and 1.","Sites 25–28"));
  events.push(point(sim,end,0,2,[0,1],first?"Alarm":"Lock",first?"The first 01":"Quiet forever",
    first?"This is the first match at the fixed pair. Every previous tick was checked.":
    "The low 13 cells have reached a set proved to exclude all future reports, even when the source keeps writing.","Sites 0–1"));
  return lesson(sim,p,events,edit,"One continuously armed pair",
    "These checkpoints help you follow the computation. The detector checks the same two sites between them.",
    {first,locked,raw,launch});
}

export function sieve(p){
  if(!/^[01-]$/.test(p.word))throw Error("Enter 0, 1 or − for empty.");
  const w=p.word==="-"?"":p.word,edit=w==="1"?[196,242]:undefined;
  const sim=packedOrbit(install(w,p.mode),4500,-530,850,changes(p,edit));
  const events=[point(sim,0,7,27,[26],"Start","A longer test",
    "This receiver compares sites 7 through 33 with a fixed word on every tick. The highlighted cell is the final bit of the test.","Site 33")];
  if(edit)events.push(point(sim,196,242,1,[0],"Write","The first marked one",
    "The unmarked slot made a one. The physical tap encodes it with a low bit."+
    (p.flip?" This separate run inverts only that cell.":" Try changing that one cell in a diagnostic run."),"Tap 4"));
  const literal="111100010111010101001000000";
  const first=scan(sim,7,literal);
  if(p.flip&&edit){
    const ordinary=packedOrbit(install(w,p.mode),4500,-530,850);
    const t=scan(ordinary,7,literal);
    events.push(point(sim,t,7,27,[26],"Check","The ordinary report is missing",
      "At this same tick the unedited row matches the entire word. The diagnostic copy disagrees at site 33.","Site 33"));
  }
  const locked=first===null?detector(sim,0).locked:null;
  const end=first??locked;
  check(end!==null);
  const returns=[];
  for(let t=16;t+4<end;t+=20){
    if(sim.read(t,27,5)!=="10001")continue;
    if(sim.read(t,22,5)!=="10100"||sim.read(t+2,22,5)!=="10100")continue;
    returns.push(t);
    for(const delay of [0,2])events.push(point(sim,t+delay,22,5,taps(5),delay?"Again":"Pulse",
      delay?"The second pulse also fails":"A possible contact",
      "Sites 22 through 26 read 10100. The full test still fails. Four ticks after the first contact the receiver is ready again.","Short word"));
  }
  events.push(point(sim,end,7,27,[26],first?"Alarm":"Lock",first?"All 27 bits agree":"No future match",
    first?"The highlighted bit at site 33 is low. This is the first appearance of the full word at the detector.":
    "The receiver has entered a closed region. Lean proves this trajectory stays silent forever.","Site 33"));
  return lesson(sim,p,events,edit,"Rejecting a pair of pulses",
    "The five-bit contact is too short to identify a mark. The detector checks the full 27-cell word.",
    {first,locked,returns});
}

export function aperture(p){
  const w=p.word;
  if(!/^[01]{1,32}$/.test(w))throw Error("Enter 1 to 32 data bits.");
  const tile=little(0xc87,12),raised=little(0xe87,12);
  const seed=row(tile.repeat(w.length+1)+[...w].map(b=>b==="1"?raised:tile).join(""),
    0,[...tile].reverse().join(""),tile);
  const site=12*(w.length+1)+5;
  const index=w.includes("1")?w.indexOf("1"):w.length-1;
  const edit=[30*index+12,site],end=60*w.length+60;
  const sim=packedOrbit(seed,end,-530,site+530,changes(p,edit));
  const first=scan(sim,-1,"01");
  const events=[point(sim,0,site+4,1,[0],"Start","One tile per bit",
    "Each data bit b gives the initial tape group 1b000. There are five instructions. Slot four is marked, so the initial tape cannot trigger it.","First bit")];
  for(let i=0;i<=index;i++){
    const t=30*i+6;
    events.push(point(sim,t,site+3,1,[0],"Read","Group "+(i+1),
      "Read the data bit for slot one. A one causes the program to append 00001. A zero adds nothing in this slot.","Input"));
    events.push(point(sim,t+6,site,1,[0],"Write","The bit reaches the sender",
      p.flip&&i===index?"A diagnostic copy flips this bit after reading it. Compare when 01 first arrives.":
      "The same site records each bit after six ticks. The highlighted value comes from the physical row.","Sender"));
    check(sim.cell(t,site+3)===+w[i]&&sim.cell(t+6,site)===+w[i]);
  }
  if(first!==null){
    if(p.flip&&w.includes("1"))events.push(point(sim,first-3,-1,2,[0,1],
      "Check","Still no report","At this tick the original row already reads 01. The diagnostic copy needs three more ticks.","Sites −1, 0"));
    for(const dt of [7,4,1])events.push(point(sim,first-dt,0,2,[0,1],
      dt===1?"Gate":"Pair",dt===1?"Two low inputs":"A low on one side",
      dt===1?"The low pair makes the next update at site 0 copy its high left neighbor.":
      "This pair does not produce the alarm. Keep checking the same sites every tick.","Sites 0–1"));
  }
  events.push(point(sim,first??end,-1,2,[0,1],first?"Alarm":"Loop",
    first?"First 01 at the fixed pair":"The tape keeps circulating",
    first?"This is the first report, after checking from tick zero.":
    "Every bit is zero. The initial tape returns after one pass. The physical background repeats and never reports.","Sites −1, 0"));
  const j=5*w.length+5*index+9;
  return lesson(sim,p,events,edit,"From each data bit to the sender",
    "This five-slot family reduces to finding the first one. A general detector would also need to handle unknown future appends.",
    {first,step:w.includes("1")?j:null});
}

export function bellStation(p){
  if(!["1","10"].includes(p.word))throw Error("Enter 1 for a generated mark or 10 for a silent cycle.");
  const one=p.word==="1";
  const seed=row(little(one?0x15689da6abf1de4n:0x15609da6abf1de4n,58),1,stopWall,
    little(0x54cf259fb5dc7f382511a0731f6eac276848n,143));
  const edit=[396,444],sim=packedOrbit(seed,4000,-530,1350,changes(p,edit));
  const {first,locked}=detector(sim,0),events=[],pulses=[];
  for(let t=0;t<396;t+=2)if(sim.cell(t,54+t))pulses.push(t);
  check(pulses.length===15);
  const view=(t,id,label,info)=>events.push(point(sim,t,48+t,15,[0,6,14],id,label,info,"Three taps"));
  events.push(point(sim,0,48,1,[0],"Start","Only site 48 differs",
    "Switch the tape between 1 and 10. Everything except this cell stays the same, including both periodic backgrounds.","Input"));
  view(pulses[0],"Pulse","An early high bit",
    "The middle tap is high. This happens 15 times on even ticks before the next launch. The fixed alarm has stayed quiet.");
  if(!one)view(136,"Alias","A misleading snapshot",
    "The entire moving right half from here matches the positive row at tick 396. The first command is still running.");
  view(292,"Again","The same taps appear early",
    "These values will recur at the next command. Sampling the moving taps without checking timing could give a false report.");
  view(396,"Read",one?"A generated mark":"A zero is next",
    (one?"The first command appended a one. That one is the entire tape in the marked slot.":
    "The tape is now 01. The marked slot sees a zero and the program keeps going.")+
    (p.flip?" The diagnostic copy inverts only the first tap, site 444.":" Try flipping site 444 in a diagnostic copy."));
  if(!p.flip){
    view(472,"Pop",one?"The tape empties":"The tape becomes 1",
      one?"The marked command consumed the final one. Its effect can still reach the fixed pair.":
      "The zero was removed. Slot two now consumes the one and appends 10.");
    if(!one)view(568,"Loop","The initial tape returns",
      "The three launch states repeat forever. Only the separate observer uses their timing.");
  }
  events.push(point(sim,first??locked,0,2,[0,1],first?"Alarm":"Lock",
    first?"First 01 at sites 0 and 1":"No future report",
    first?"Every earlier tick has been checked. The two fixed sites now report.":
      "The receiver has reached a closed set of prefixes proved to prevent every later 01.","Fixed pair"));
  return lesson(sim,p,events,edit,"A fixed pair listens through every pulse",
    "A separate reader uses five moving cells at scheduled times to verify the source. The stationary detector uses neither the cells nor the schedule.",
    {first,locked,pulses});
}

export {age,little,changes,lesson,taps,scan};
