// Additional stationary receivers. All display values come from a single
// evolving row. The ordinary detector is sampled between every checkpoint.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {detector} from "./commands.mjs";
import {check} from "./readback.mjs";
import {stopWall,packets,final,safe} from "./controller-data.mjs";
import {age,little,changes,lesson,taps,scan} from "./halt.mjs";

const reverse=s=>[...s].reverse().join("");
const encode=v=>parseInt(reverse(v),2);
function undo(bits,steps){
  // Read rows from the high end, solving left = next XOR (middle OR right).
  const data=Uint8Array.from(bits,Number);
  for(let k=0;k<steps;k++){
    let x=0,y=0;
    for(let i=data.length-1;i>=0;i--){
      const z=data[i]^(x|y);
      data[i]=z;y=x;x=z;
    }
  }
  return data.join("");
}
function advance(x,n){
  for(let i=0;i<n;i++)x^=(x>>>1)|(x>>>2);
  return x;
}

export function queueTwin(p){
  if(!/^(?:[0-9]|1[0-9]|20)\/[01]{2}$/.test(p.word))
    throw Error("Enter a count from 0 to 20, a slash and two bits. Try 2/10.");
  const [count,pair]=p.word.split("/"),n=+count,entry=10*n;
  let tape=pair;
  for(let i=0;i<n;i++)tape=(tape.endsWith("1")?"10000":"00010")+tape.slice(0,-1);
  const a=age(pair),top=advance(55<<17,1+4*a);
  const dest=little(0xabf1de4,28)+little(0x2499a,19)+little(top,23);
  const seed=row(undo(reverse(stopWall).repeat(n)+dest,entry).slice(entry),1-155*n,stopWall);
  const one=pair.startsWith("1"),writes=pair.replaceAll("0","");
  const head=4*(8*age(pair[1]+(one?"1":""))-a),next=4*(64*age(writes)-a);
  const write=one?head:next,edit=writes?[entry+write,48+write]:undefined;
  const sim=packedOrbit(seed,entry+21000,-540,14450,changes(p,edit));
  const events=[point(sim,0,48-entry,23,[7,14],"Start","Two independent letters",
    "The tape "+tape+" will reduce to "+pair+" after "+n+" earlier appends. The two highlighted taps are part of the input code.","Taps")];
  check(sim.read(entry,1,70)===dest);
  if(entry)events.push(point(sim,entry,48,23,[7,14],"Return","The remaining tape is "+pair,
    "Five commands per group have completed. The next two commands each append a one if they read one.","Taps"));
  if(edit)events.push(point(sim,...edit,1,[0],"Write","First fresh one after the return",
    "This write becomes the head for the marked command."+
    (p.flip?" This separate copy inverts just this cell.":" Invert this cell in a diagnostic copy to test its effect."),"New one"));
  if(head!==write||!edit)events.push(point(sim,entry+head,48+head,1,[0],"Pop","The first input is gone",
    "The second command now reads the remaining input letter.","Tap"));
  if(writes&&!p.flip&&next!==write)events.push(point(sim,entry+next,48+next,1,[0],"Mark","Both inputs are gone",
    "The tape is "+writes+". Its head is a generated one in the marked slot.","Tap"));
  let first=null,locked=null,flag=null;
  for(let t=0;t<=sim.end;t++){
    if(sim.read(t,-7,9)==="000101101"){first=t;break;}
    if(t<entry)continue;
    if(flag===null&&sim.read(t,25,4)==="0110")flag=t;
    if(!((t-entry)%10)&&safe.includes(encode(sim.read(t,1,13)))){locked=t;break;}
  }
  check((first??locked)!==null);
  if(flag!==null&&flag<(first??locked))events.push(point(sim,flag,25,4,taps(4),"Pulse","An unreliable pulse",
    "Even input 00 can make this sequence. The nine-cell alarm is still waiting.","Sites 25–28"));
  events.push(point(sim,first??locked,-7,9,taps(9),first?"Alarm":"Lock",
    first?"All nine cells match":"No future alarm",
    first?"This is the first complete match. Either source bit can cause it.":
    "The receiver has reached a set of states proved to exclude all later matches.","Sites −7 to 1"));
  return lesson(sim,p,events,edit,"One receiver for both generated writes",
    "The installer prepares the return time from the tape length. The nine-cell test runs on every tick.",
    {first,locked,tape,entry,write:edit?.[0]??null,flag});
}

export function shutter(p){
  if(!/^[0-9]\/[0-9]$/.test(p.word))throw Error("Enter two levels from 0 to 9. Try 5/6.");
  const [n,m]=p.word.split("/").map(Number),cap=9;
  const plate=little(0x616731d99ced277392fc8e7f03e9c0c217n,137);
  const close=k=>137*(k+1),arrive=k=>close(k)+64,width=k=>31+42*close(k);
  const t=close(m),source=plate.repeat(41*(m+1))+little(0xaa9c7f2a,32);
  const low=plate.repeat(42*(cap-m))+undo(source,t)+"0".repeat(t);
  const high="0".repeat(arrive(n)-1)+"1"+"0".repeat(arrive(cap)-arrive(n));
  const seed=row(low+high,-width(cap),reverse(plate));
  const sim=packedOrbit(seed,arrive(cap)+600,-600,arrive(cap)+540);
  let first=null,temporal=null,lead=null,history="";
  for(let tick=0;tick<=sim.end;tick++){
    const v=sim.cell(tick,0);
    history=(history+v).slice(-80);
    if(v){
      if(lead===null)lead=tick;
      if(first===null&&sim.read(tick,-64,65)==="0".repeat(64)+"1")first=tick;
    }
    if(temporal===null&&history==="0".repeat(77)+"110")temporal=tick;
  }
  check(lead!==null&&((first===null&&temporal===null)||temporal===first+2));
  const signature=[0,1,2].map(i=>sim.cell(lead+i,0)).join("");
  const events=[point(sim,0,arrive(n),1,[0],"Start","Two distances set the race",
    "The single one on the right encodes the first level. The left part of the row independently sets the guard. Both fronts travel toward site zero.","Right front")];
  events.push(point(sim,lead-1,0,1,[0],"Wait","Site zero stays low",
    "A single high value will not tell us who arrived first. Watch this site for three more ticks.","Site 0"));
  events.push(point(sim,lead,-64,65,[64],"High",first?"The spatial pattern matches":"A high with the wrong neighbors",
    first?"The 64 sites on the left are all zero. The first front won. The single-site test still needs two more readings.":
    "The left front arrived first. At least one of the 64 sites to the left is already high. The spatial test rejects this pulse.","Site 0"));
  events.push(point(sim,lead+1,0,1,[0],"Again","Two high readings",
    "The last two bits are 11. A zero next would complete the 80-tick time word.","Site 0"));
  events.push(point(sim,lead+2,0,1,[0],temporal?"Alarm":"Quiet",
    temporal?"The time word ends in 110":"The time word ends in 111",
    temporal?"After 77 zeros, site zero has produced 110. The first level is smaller. Both detector tests agree.":
    "The guard arrived in time. Neither detector will report, even if the tag tape keeps rewriting.","Site 0"));
  return lesson(sim,p,events,undefined,"Two tests of the same event",
    "Only the two input levels set the initial fronts. This comparison has a decidable answer for every pair.",
    {first,temporal,lead,signature});
}

const flare=little(0x85ade5a420fa313a3bdf23c1cdcca43cbe7n,143);
const phase=i=>flare[(i%143+143)%143];
const west=Array.from({length:143},(_,i)=>phase(46-i)).join("");

export function bellRelay(p){
  if(!/^[01]{2,16}$/.test(p.word))throw Error("Enter 2 to 16 bits. The last bit follows the blocks.");
  const bits=p.word,n=bits.length-1,tape=bits.slice(0,n).split("").map(b=>b+"01").join("")+bits[n];
  const cap=123+286*n,limit=1443+1606*n;
  const stripe=Array.from({length:cap-9},(_,i)=>phase(47+i));
  for(let i=0;i<bits.length;i++)stripe[143*(n+i)+12+(i>0)]=bits[i];
  const seed=row(stripe.join("")+little(176,8)+"0".repeat(limit-cap-8)+"1",9,west);
  const end=40+286*(2*n+2),run=edit=>packedOrbit(seed,end,-536,143*n+540,edit);
  const ordinary=run(),pins=[];
  for(let k=0;k<=2*n;k++){
    const tick=22+286*k;
    pins.push(tick);
    if(!ordinary.cell(tick,12))break;
  }
  const last=pins.at(-1),edit=[last,12];
  const sim=p.flip?run(changes(p,edit)):ordinary;
  const first=scan(sim,-2,"0011"),mark=ordinary.cell(last,12)?null:3*(pins.length-1)+1;
  const events=[point(sim,0,21+143*n,1,[0],"Start","One site per variable bit",
    "Tape "+tape+" has "+n+" blocks and a final bit. Each input letter goes to its own site in a period-143 background.","First input")];
  for(let i=0;i<pins.length;i++){
    const tick=pins[i],j=3*i+1,b=sim.cell(tick,12),generated=j>=tape.length;
    check(sim.cell(tick-1,12)===1);
    const selected=tick===last&&p.flip;
    events.push(point(sim,tick,12,1,[0],b?"Miss":"Mark",
      "Step "+j+(b?" reads zero":" reads a generated one"),
      (generated?"The original tape is gone. ":"This is an original zero. ")+
      "Site 12 holds the complement of the current head."+
      (selected?" This diagnostic copy changes that cell immediately after the reading.":""),"Inverted head"));
  }
  if(p.flip&&mark!==null)events.push(point(sim,last+18,-2,4,taps(4),"Delay","The ordinary report is gone",
    "The single change has prevented the match at its original tick. Continue checking for another match.","Fixed test"));
  events.push(point(sim,first??end,-2,4,taps(4),first?"Alarm":"Loop",
    first?"First 0011 at the fixed station":"An endless silent cycle",
    first?(p.flip?"This is the first report on the edited copy. Only the original orbit represents the input.":
      "The first marked one arrived 18 ticks ago. Every earlier row, including every gap between commands, was checked."):
      "The source keeps appending. The same four cells stay quiet forever. The proof covers every length of this input family.","Sites −2 to 1"));
  return lesson(sim,p,events,edit,"The same four cells listen on every tick",
    "The numbered steps are an external check on the head. The physical alarm only tests 0011 at sites −2 through 1.",
    {first,mark,tape,pins});
}

export function batch(p){
  const raw=p.word.trim().split(/\s+/);
  if(raw.length>3||raw.some(s=>!/^[01]{0,8}\/[01]{0,8}$/.test(s))||
     p.word.replace(/[^01]/g,"").length>16)
    throw Error("Try 101/11 1111/0000. Use 1 to 3 pairs, at most 8 bits per field and 16 bits total.");
  const fields=raw.map(s=>s.split("/"));
  const steps=6*fields.reduce((n,[u,v])=>n+u.length+v.length+2,0);
  const depth=Math.max(1,Math.max(...fields.flat().map(x=>x.length)).toString(2).length);
  const counts=fields.map(pair=>pair.map(s=>s.replaceAll("0","").length));
  const probes=[{a:0,b:0,pad:steps}];
  for(let d=0;d<depth;d++)for(const [i,[m,n]] of counts.entries()){
    const x=m>>d,y=n>>d;
    probes.push({a:x&1,b:y&1,pad:3*(x+y+2),x,y,i,d});
  }
  const commands=[];
  let step=0;
  for(const v of probes){
    const {a,b,pad}=v;
    for(let j=0;j<25*pad-76+1-b;j++)commands.push(3);
    commands.push(...packets[0],...packets[1-a]);
    if(b)commands.push(3);
    commands.push(...packets["?"]);
    step+=pad;
    v.test=100*(step-1);
  }
  commands.push(...final);
  const tail=100*step+60;
  const seed=batchSeed(commands,tail+600),sim=packedOrbit(seed,tail,-540,540);
  const {first,locked}=detector(sim,tail),end=first??locked;
  const events=[point(sim,0,2,1,[0],"Start","Load all digit comparisons",
    "The tag input contains "+steps+" bits. Its first pass can only write records. The initial row holds all digit pairs and delays, even those after a possible mark.","Register")];
  events.push(point(sim,100*steps,2,1,[0],"Load","The first pass is complete",
    "The generated counts are "+counts.map(q=>"("+q.join(", ")+")").join(" ")+". Check each low digit, then halve the counts and repeat.","Register"));
  for(const {a,b,x,y,i,d,test} of probes.slice(1)){
    if(test>=end)break;
    const at=test-4*b;
    check(sim.cell(at,-1)===b&&sim.cell(at,2)===a&&sim.cell(test,2)===(a^b));
    events.push(point(sim,at,-1,4,[0,3],"Pair","Record "+(i+1)+" · digit "+(d+1),
      "The counts are "+x+" and "+y+". Their low bits meet at sites 2 and −1. The left cell shows the right operand.","Right · left"));
    if(b)events.push(point(sim,test,2,1,[0],"XOR","Read the XOR",
      "The right operand was one. The four-tick wait inverted the register. The current value is the XOR.","Output"));
    if(test+100<end)events.push(point(sim,test+100,2,1,[0],"Reset","Ready for the next pair",
      "The two digits matched. The register is reset and the rest of the comparison program remains in place.","Register"));
  }
  events.push(point(sim,end,0,2,[0,1],first?"Alarm":"Lock",first?"First unequal digit":"Every record passed",
    first?"The tag machine marked step "+((first-1)/100)+". The fixed pair first shows 01 one tick after the comparison.":
    "The tag tape eventually repeats with zero counts. The physical receiver has reached a permanently silent set.","Sites 0–1"));
  return lesson(sim,p,events,undefined,"A fresh comparison for each generated record",
    "The installer prepares each operand independently. It does not compare the fields. Only the fixed pair is needed to hear the alarm.",
    {first,locked,probes});
}

// Solve up to 4096 ticks of the left half in one BigInt per column.
// The clipped west side extends beyond the whole viewing light cone.
function batchSeed(commands,width){
  const clock=commands.map(x=>"0"+"1".repeat(x)).join("");
  const data=Uint8Array.from(stopWall.repeat(Math.ceil(width/155)).slice(0,width),Number);
  for(let k=clock.length;k>0;k-=4096){
    const part=clock.slice(Math.max(0,k-4096),k);
    let x=BigInt("0b"+reverse(part)),right=0n;
    const top=1n<<BigInt(part.length-1);
    for(let j=0;j<width;j++){
      const next=(x>>1n)|(data[j]?top:0n);
      data[j]=Number(x&1n);
      const left=next^(x|right);
      right=x;x=left;
    }
  }
  return row(data.reverse().join("")+little(164,8),1-width,stopWall);
}

// A 17-bit key reaches one selected tap. The earlier upper word
// determines the boundary while the west side is prepared.
export function queueSwitch(p){
  const w=p.word==="-"?"":p.word;
  if(w.length>25||!/^([01]?|001(101)*1|101(101)*0)$/.test(w))
    throw Error("Try 1, 0, −, 1010 or 0011. Insert up to seven extra 101 groups before the last bit.");
  const t=Math.max(0,w.length-1),wait=t?6:98,n=t?14+8*t:68,a=12+13*n;
  const raw=advance(27<<7,2*(age(t?w.at(-1)+w[0]+w.at(-1):w)%32)+1);
  let bits=Array.from({length:a-9},(_,j)=>phase(37+9+j-a)).join("")+little(0x2d1,17);
  for(let k=wait-1;k>=0;k--){
    let x=advance(raw,k),y=x>>>1&1;
    x&=1;
    const s=Array(bits.length-1);
    for(let j=bits.length-1;j>=1;j--){
      const z=+bits[j]^(x|y);
      s[j-1]=z;y=x;x=z;
    }
    bits=s.join("");
  }
  bits+=little(raw,12);
  for(let i=0;i<t;i++)bits=undo(bits.slice(1),1);
  const seed=row(bits+"0",9,west),open=t+wait,edit=[open,a+17];
  const end=open+3+26*(n+2)+11;
  const sim=packedOrbit(seed,end,-540,a+560,changes(p,edit));
  const first=scan(sim,-2,"0011");
  const sample=sim.cell(open,a+17),socket=encode(sim.read(open+3,a+7,8));
  check(socket===48+128*(sample^(p.flip?1:0)));
  const events=[point(sim,0,9,4,taps(4),"Start",t?"A chain of prior writes":"One short input",
    t?"Before the switch opens, "+t/3+" commands write 01. The gate is placed using the tape length.":
    "The installer uses the same arrival time for 0, 1 and the empty tape.","Sites 9–12")];
  if(t)events.push(point(sim,t,a+17-wait,12,[0],"Return","The prepared prefix ends",
    "The block writes are done. Six more ticks bring the marked head to the receiver.","Moving tap"));
  events.push(point(sim,open,a+17,1,[0],"Tap",sample?"A high tap closes the gate":"A low tap opens the gate",
    "A single cell controls whether the fixed word ever appears."+(p.flip?" This separate copy inverts it after sampling.":" Try flipping this site in a diagnostic run."),"Head tap"));
  events.push(point(sim,open+3,a+7,8,[7],"Gate",socket===48?"The signal can pass":"The signal is blocked",
    "The eight cells now encode "+socket+". The two resulting profiles differ at one site.","Gate"));
  events.push(point(sim,first??end,-2,4,taps(4),first?"Alarm":"Quiet",first?"First match at the fixed guard":"The guard stays silent",
    first?"The complete word appears at sites −2 to 1. No previous tick had a match.":
    "The certified closing profile excludes every future match."+(t&&!p.flip?" The source still writes forever.":""),"Sites −2 to 1"));
  return lesson(sim,p,events,edit,"Flip a generated signal in either direction",
    "The ordinary run needs no intervention. The diagnostic copy changes just one site at the opening.",
    {first,open,sample,socket});
}

export {advance,phase,west,undo};
