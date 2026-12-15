import {stationaryInverse as rewind} from "./kernel.mjs";
// The only external changes to a run are explicit diagnostic flips.
// Source tables and launch ages annotate the measured Rule 30 gates.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps,scan} from "./halt.mjs";
import {undo} from "./halt-lab.mjs";
import {columns} from "./halt-lines.mjs";
import {rail} from "./halt-live.mjs";
import {fuel,tape,grid} from "./halt-canals.mjs";
import {deck,octets,fives} from "./halt-contact-data.mjs";

const offsets=[0,432,28080],alarm="011010111010000";
const addresses=new Map([747,951019,5030635].map((m,i)=>[little(m,23),4+6*i]));
function dockSeed(echo,w){
  const T=echo?2+76*2**(3*w.length):32770;
  const gap=echo?28080:432;
  const raw=deck>>BigInt(28080-gap);
  const bits=[...undo(little(raw,gap+11),2)];
  const letters=echo?[w[1],w[3]].filter(Boolean):w;
  for(let i=0;i<letters.length;i++)bits[gap-offsets[i]]^=Number(letters[i]);
  return {T,seed:row(bits.join(""),-T-gap)};
}

function dockTrial(sim){
  // Every candidate word needs a high cell at site 10.
  for(let t=0;t<=sim.end;t++)if(sim.cell(t,10)&&sim.read(t,0,15)===alarm)return t;
  return null;
}
export function dock(p){
  const echo=p.mode==="qecho",w=p.word;
  if(echo&&!/^1(?:[01]0){0,2}$/.test(w))throw Error("Try 1, 100, 110 or 10000. Use 1 followed by at most two bit-zero pairs.");
  if(!echo&&!/^[01]{2}$/.test(w))throw Error("Use two bits. Try 01 and 00.");
  const {T,seed}=dockSeed(echo,w);
  const input=echo?w:"1"+w[0]+"0"+w[1],append=echo?"10":"0";
  const letters=[...(input.slice(1)+append)].filter((_,i)=>!(i%2));
  const last=Math.min(letters.length-1,(letters.join("")+"1").indexOf("1"));
  const delta=offsets[last],edit=delta?[T,-delta]:[T-1,-1];
  // Compute through all input-dependent slots even on an early success.
  const sim=packedOrbit(seed,T+offsets[letters.length-1],-520,520,changes(p,edit));
  const first=dockTrial(sim);
  const events=[point(sim,0,-T,11,[0,10],"Start","Start with tape "+input,
    "The marked slot is the second instruction. Its head travels toward site 0. Only the observed cone is needed for this replay.","Moving patch")];
  events.push(point(sim,1,(echo?11:9)-T,2,[0,1],"Table","Read the program header",
    "A leading one writes "+append+". The first command runs through tick "+T+". All the while, the detector compares sites 0–14 with the same word.","Raw header"));
  check(events[1].raw===(echo?"10":"01"));
  const generated=echo&&2*last+1===w.length;
  const changed=p.flip&&delta;
  const labels=[];
  if(!delta)events.push(point(sim,T-1,-1,1,[0],"Ray","One tick before the first trial",
    "This ray is about to reach site 0. A diagnostic edit here changes the letter that the fixed word sees.","Input ray"));
  for(let i=0;i<=last;i++){
    const t=T+offsets[i],label=addresses.get(sim.read(t,1,23)),v=1-sim.cell(t,0);
    check(label===4+6*i&&v===(+letters[i]^Number(!!p.flip&&i===last)));
    labels.push([t,label,v]);
    if(!i&&delta){
      events.push(point(sim,T,-delta,1,[0],"Write","The first command has written "+append,
        "At the detector, tap 4 just read zero. At site −"+delta+", the highlighted cell will reach the final trial."+
        (generated?" This is the ray carrying the generated one.":" This ray carries a later input letter.")+
        (changed?" This diagnostic flips it just after the sample.":""),"Incoming ray"));
      continue;
    }
    const yes=v===1;
    const quiet=!yes&&i===last;
    events.push(point(sim,t,0,15,[0],yes?"Alarm":quiet?"Quiet":"Miss","Tap "+label+" reads "+v,
      "Sites 1–23 identify tap "+label+". Site 0 is the complement of the head. "+
      (yes?"This is the first match of "+alarm+".":
      !quiet?"No report. The next trial reads the next addressed tap.":
      p.flip?"The edited run is quiet through this trial.":"The receiver is now silent forever."),
      "Inverted head"));
  }
  const seen=first!==null&&first<=T+delta?first:null;
  check(seen===(labels.at(-1)[2]===1?T+delta:null));
  return lesson(sim,p,events,edit,"Read the same fifteen sites every tick",
    "A moving tap only counts here when it actually reaches the stationary detector. Trial times are annotations.",
    {first:seen,labels,generated});
}

const wall=columns(13,0x13d6,0x1290,533);
export function gap(p){
  if(!/^(?:[0-9]|[1-3][0-9]|40)\/[01]{1,24}$/.test(p.word))
    throw Error("Try 5/0001001. Enter a cutoff from 0 to 40 and up to 24 bits.");
  const [count,bits]=p.word.split("/"),n=Number(count);
  const drive="0".repeat(n)+"1".repeat(30)+"0100010",width=41*drive.length;
  const seed=row(rewind(drive,wall,width)+bits,1-width,wall);
  const sim=packedOrbit(seed,drive.length+104,-520,520);
  const first=scan(sim,0,"01");
  check(first===(bits.slice(0,n).includes("1")?bits.indexOf("1"):null));
  const events=[];
  if(first!==0&&n!==0)events.push(point(sim,0,1,bits.length,taps(bits.length),"Start","Read from the left",
    "Each high site is a request. The receiver tests them until tick "+n+". A request exactly at the cutoff arrives too late.","Pins"));
  if(first!==null){
    if(first>1)events.push(point(sim,first-1,0,3,[2],"Ray","The first request approaches",
      "The blank interval has closed to a single zero in front of this one.","Incoming bit"));
    events.push(point(sim,first,0,2,[0,1],"Alarm","The receiver sees 01",
      "Only the earliest request matters. The pair at sites 0 and 1 is already a report.","Alarm"));
    if(!first)events.push(point(sim,1,0,2,[0,1],"After","The alarm occurred at initialization",
      "The first request was already present on the starting row.","Sites 0–1"));
  }else{
    events.push(point(sim,n,0,2,[0,1],"Shut","The reading window closes",
      "Site 0 goes high for thirty ticks. No later bit can create an alarm.","Sites 0–1"));
    events.push(point(sim,drive.length,1,11,taps(11),"Lock","Enter the permanent lock",
      "This eleven-bit state is in a closed set. The proof allows an arbitrary new bit on the right every tick.","Guard"));
  }
  return lesson(sim,p,events,null,"A deadline and an independent stream of requests",
    "The western strip depends only on the cutoff. All input letters go to its right.",{first});
}

const beatStrip=new Map();
const ending=columns(12,767,0,139);
function loadBeat(n,pins){
  const cutoff=15+129*n-30;
  if(!beatStrip.has(cutoff)){
    const drive="0".repeat(cutoff)+"1".repeat(27)+"0100";
    const width=1+46*(drive.length/4);
    const terminal="1"+ending.slice(1).repeat(Math.ceil(width/138));
    beatStrip.set(cutoff,rewind(drive,terminal,width));
  }
  const west=beatStrip.get(cutoff);
  const east=new Array(Math.max(...pins)+1).fill("0");
  for(const instant of pins)east[instant]="1";
  return row(west+east.join(""),1-west.length,ending.slice(1));
}
export function beat(p){
  if(!/^[01]\/[01]$/.test(p.word))throw Error("Use bound / mask. Compare 1/1, 0/1 and 1/0.");
  const [bound,mask]=p.word.split("/").map(Number);
  const h=1,slots=[1-mask,1];
  const port=i=>12*(2*Math.floor(fuel(h)/36)+7*i),tick=i=>15+129*port(i);
  const seed=loadBeat(port(bound),slots.map(tick));
  const k=tick(0),edit=[k-1,2],cut=tick(bound)-30,end=tick(1)+72;
  const sim=packedOrbit(seed,end,-520,520,changes(p,edit));
  const first=scan(sim,0,"01"),events=[point(sim,0,k+1,1,[0],"Start",
    mask?"Send one candidate":"Leave this slot empty",
    "The bit at site "+(k+1)+" depends only on the mask. The bound sets a separate western deadline at tick "+cut+".","Request")];
  // Independently execute the literal binary tape. The source is never
  // used to set a cell after initialization or to select alarm samples.
  let q=slots.map(i=>tape(h,i,bound,true,false).repeat(43)).join("").split("");
  let visits=0;
  const stop=p.flip?k:end;
  for(let j=0;j<=stop;j++){
    const bit=q[j],phase=j%36;
    if(phase===15){
      ++visits;
      check(sim.read(j-1,0,3)==="00"+bit);
      if(j===15||j===k-36)events.push(point(sim,j-1,0,3,[2],"Visit","Command "+j+" will read zero",
        "The tag queue now contains "+(q.length-j)+" bits. Sites 0 and 1 are low. Site 2 supplies the head one tick early.","Head"));
      if(j===k)events.push(point(sim,j-1,0,3,[2],"Gate","Visit "+visits+" to phase 15",
        "The head is "+bit+". Site 2 alone controls the next value at site 1."+
        (p.flip?" In this diagnostic copy it changes just after the sample.":""),"Head"));
      const v=Number(bit)^Number(!!p.flip&&j===k);
      check(sim.read(j,0,2)==="0"+v);
      if(v){check(first===j);break;}
    }
    if(bit==="1"&&grid[phase])q.push(...grid[phase]);
  }
  check(first===((!!(bound&&mask)!==!!p.flip)?k:null)||p.flip&&first>k);
  if(cut<k)events.push(point(sim,cut,0,2,[0,1],"Close","The receiver closes",
    "The western side takes control before the candidate arrives. Every remaining request is too late.","Gate"));
  const yes=first===k;
  events.push(point(sim,k,0,2,[0,1],yes?"Alarm":"Miss",yes?"The first 01":"The detector stays at 00",
    p.flip?"This is the result of the edit. The source queue is unchanged.":
    "The stationary pair agrees with the source command on this very tick. No launch schedule controls what it reads.","Sites 0–1"));
  if(!yes&&!p.flip){
    if(cut>k)events.push(point(sim,cut,0,2,[0,1],"Close","No request got through",
      "The empty mask leaves the gate waiting until the cutoff. A high bit at site 0 starts closing it.","Gate"));
    events.push(point(sim,tick(1),0,2,[0,1],"Quiet","Even the sentinel misses",
      "The silent run keeps appending. A seven-cell invariant prevents every future 01, including after the finite replay.","Sites 0–1"));
  }
  return lesson(sim,p,events,edit,"One tag command per tick",
    "The queue runs independently. Every live phase-15 head was checked through the final checkpoint.",
    {first:yes?k:null,visits,cut,command:k});
}

const period="011110111010110";
function program(p,small){
  const match=/^([1-9]\d?)\/([01]{3})\/([0-9a-f]{1,2})$/i.exec(p.word);
  const n=Number(match?.[1]),gate=parseInt(match?.[3],16);
  if(!match||n<(small?24:6)||n>40||gate>=(small?32:256))
    throw Error(small?"Use 24–40 periods / three bits / hex 00–1f. Try 24/010/10.":
      "Use 6–40 periods / three bits / hex 00–ff. Try 9/110/e8.");
  return [n,...match[2].split("").map(Number),gate];
}

function decision(sim,t,gate,i,events){
  const first=scan(sim,0,"01"),wanted=gate>>i&1;
  check(first===(wanted?t:null));
  events.push(point(sim,t,0,2,[0,1],wanted?"Alarm":"Quiet","Table bit "+i+" is "+wanted,
    wanted?"This is the first 01 anywhere in the history at sites 0 and 1.":
    "The result is zero. The orbit has entered a family proved to stay silent forever.","Detector"));
  return first;
}
export function octo(p){
  const [n,a,b,c,gate]=program(p,false),i=a+2*b+4*c;
  const base=15*n,t=129+70*n;
  const head=rail(t,little(octets[gate],40)+"0");
  const east=[...period.repeat(n+2)];
  const patch=0x6596a4^(a*0x100400)^(b*0xc0285)^(c*0x42c10a);
  east.splice(base,23,...little(patch,23));
  const seed=row(head+east.join(""),1-head.length,"10",period);
  const sim=packedOrbit(seed,t+96,-520,base+520);
  const events=[point(sim,0,base+1,23,[10,0,1],"Start","Load "+a+b+c+" into one small patch",
    "Each of the 23 cells is constant or holds one input or its complement. The selected western strip depends only on the truth table.","Input sites")];
  const want=[23,210,180].map(m=>m>>i&1).join("");
  for(let k=6;k<=n;k++){
    const d=129+70*k,j=15*(n-k)+17;
    const bits=[j,j+1,j+4].map(x=>sim.cell(d,x)).join("");
    check(bits===want);
    if(k===6||k===n||k===7||k===Math.floor((n+6)/2))
      events.push(point(sim,d,j,5,[0,1,4],"Triple","Three generated choices · "+bits,
        "The first bit is the complement of majority. The scanner uses all three bits to select appendants. "+
        (k<n?"The same triple will reappear 15 cells left after 70 ticks.":"The western rail can now select an outcome."),"Control bits"));
  }
  const first=decision(sim,t+40,gate,i,events);
  return lesson(sim,p,events,null,"A programmed three-input decision",
    "Choose any hex table from 00 to ff. Table bit a + 2b + 4c determines which triples may report.",
    {first,triple:want,choices:3*(n-5)});
}

export function quint(p){
  const [n,a,b,z,gate]=program(p,true),i=z||p.flip?4:a+2*b;
  const base=15*n,t=18+70*n,control=base-81;
  const head=rail(t,little(fives[gate],44)+"0");
  const east=[...period.repeat(n+71)];
  east.splice(base,22,...little(0x353564,22));
  east[base+4]=a;east[base+14]=b;east[base-169]=z;
  const seed=row(head+east.slice(0,base+1052).join(""),1-head.length,"10",period.slice(2)+period.slice(0,2));
  const edit=z?undefined:[443,control];
  const sim=packedOrbit(seed,t+96,-520,base+520,changes(p,edit));
  const value=z?1-a|b:a^b;
  check(sim.cell(443,control)===value);
  const events=[
    point(sim,0,base+5,11,[0,10],"Start","Start with "+a+" and "+b,
      "The other input z = "+z+" sits at site "+(base-168)+". It chooses which control the program will generate.","Inputs"),
    point(sim,443,control,1,[0],"Control",(z?"Implication":"XOR")+" gives "+value,
      z?"The third input is one, so the fifth outcome is selected.":
      p.flip?"A diagnostic changes this generated bit. It redirects all four input pairs to outcome four.":
      "The third input is zero. Try changing just this generated bit to request an independent outcome.","Control"),
    point(sim,t,1,12,taps(12),"Read","Read the resulting prefix",
      "The arriving prefix distinguishes five outcomes. The program has one truth-table bit for each outcome.","First 12 sites")
  ];
  const first=decision(sim,t+44,gate,i,events);
  return lesson(sim,p,events,edit,"One generated cell can change the selected outcome",
    "Bits 0–3 serve the input pairs. Bit 4 is independent. A flip is a separate run with one edit.",
    {first,control:value,choice:i});
}

export function railMemory(p){
  if(!/^[01]\/(?:[0-9]|[1-9][0-9])$/.test(p.word))throw Error("Choose a bit / a sample from 0 to 99. Try 0/4.");
  const [b,k]=p.word.split("/").map(Number);
  const seed=row(little(0xa0a9ca53f4n|(BigInt(b)<<11n),40),0,"01110010100101001111110100");
  const edit=b?undefined:[68*k,11-10*k],last=k+12;
  const sim=packedOrbit(seed,68*last,-520-10*last,520,changes(p,edit));
  const events=[];
  for(let i=0;i<=last;i++){
    const j=11-10*i,v=sim.cell(68*i,j);
    check(v===Number(!!(b||p.flip&&i>k)));
    if([0,k,k+1,k+2,k+5,last].includes(i))
      events.push(point(sim,68*i,j,1,[0],!i?"Start":i===k?"Write":"Read","Sample "+i+" holds "+v,
        i===k&&edit?(p.flip?"The edit sets this one cell high after the sample. Every later sample reads one.":
        "Try flipping this cell. The unedited bit keeps travelling on its own."):
        "Read one bit every 68 ticks, ten cells left each time. The proof covers every later sample.","Stored bit"));
  }
  return lesson(sim,p,events,edit,"A moving memory with an optional write",
    "The sample number selects where to look. This memory has no stationary alarm.",
    {stored:events.at(-1).value});
}
