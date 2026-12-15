// Each example initializes one physical row. A diagnostic is a separate
// orbit with one flip after the indicated sample, never an input to the alarm.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps,scan} from "./halt.mjs";
import {advance} from "./halt-lab.mjs";
import {columns} from "./halt-lines.mjs";

const at=(sim,t,i,n,id,label,info,role)=>point(sim,t,i,n,taps(n),id,label,info,role);
const sender=(n,w,common=false)=>{
  const low=common?little(0x7e498f29cn,37):little(0x5f50982f329cn,48);
  const high=advance(common?3<<24:0x8131,2*age(w));
  return row(low+little(high,1),41*n+1,columns(13,0x13d6,0x1290,533));
};
function request(raw){
  const z=parseInt([...raw].reverse().join(""),2);
  check((z&7)===3);
  return !(z&8)||(!(z&48)&&!!(z&192));
}


export function priority(p){
  const common=p.mode==="qcommon";
  if(!/^(?:[0-9]|1[0-9]|20)\/[01]0[01]$/.test(p.word)||(common&&p.word.at(-3)!=="0"))
    throw Error("Enter 0 to 20 relays, then / and "+(common?"000 or 001.":"000, 001, 100 or 101."));
  const [k,w]=p.word.split("/"),n=Number(k),b=41*n;
  const edit=[54,b+(common?92:103)],end=688+129*n;
  const sim=packedOrbit(sender(n,w,common),end,-542,b+680,changes(p,edit));
  const first=scan(sim,0,"01"),local=scan(sim,b,"01");
  const early=!common&&w[0]==="1",high=w[2]==="1";
  const events=[at(sim,0,b+(common?38:60),1,"Load",common?"A single input cell":"First candidate",
    common?"Tape "+w+" starts with two zeros. Only the last bit varies. The two runs have the same timetable up to the third command.":
    "This cell stores the complement of the initial head. The last bit lives at site "+(b+49)+". Only those two sites vary.","Input")];
  const probe=(j,open)=>{
    const t=4+13*j;
    events.push(at(sim,t,b+1,8,open?"Send":"Wait",open?"The gate opens":"Rejected sample "+(j+1),
      open?"The local eight-cell test succeeds. A packet reaches the adjacent pair seven ticks later.":
      "The eight cells fail the local test. Another sample follows in thirteen ticks.","Gate"));
  };
  probe(0,false);
  const pin=sim.read(...edit,1);
  check(pin===(common?String(1-Number(w[2])):w[2]));
  events.push(at(sim,...edit,1,"Tap",early?"The first command is still busy":"A live read of the third bit",
    (early?"The first mark already controls the outcome. This site cannot cancel it.":
    common?"A low cell selects a one for the third command. Changing this tap reverses the eventual result.":
    "The physical tap holds "+w[2]+". A late report needs both a loaded one and a high cell here.")+
    (p.flip?" The diagnostic flips just this cell after the sample.":""),"Tap"));
  const rejects=common?38:early?22:local===null?39:44;
  for(let j=0;j<=rejects;j++){
    const z=request(sim.read(4+13*j,b+1,8));
    check(z===(j===rejects&&local!==null));
  }
  check((first!==null)===(early||(common?(high!==!!p.flip):high&&!p.flip)));
  probe(rejects-1,false);
  probe(rejects,local!==null);
  if(local!==null){
    check(local===11+13*rejects&&first===local+129*n);
    if(n)events.push(at(sim,local,b,2,"Relay","The sender reports",
      "The pair reads 01. Each 41-cell relay adds 129 ticks to the trip to the origin.","Sender"));
    events.push(at(sim,first,0,2,"Alarm","First 01 at the origin",
      "Checked every tick. The packet has crossed "+n+" relay intervals. Only these two fixed cells count.","Sites 0–1"));
  }else{
    const lock=common?676:533;
    if(lock>4+13*rejects)events.push(at(sim,lock,b+1,11,"Lock","The sender locks",
      "The eleven cells enter a set that prevents all later packets.","Shield"));
    events.push(at(sim,end,0,2,"Quiet","No report at either station",
      "The proof extends this silence to all future ticks, including every later opening of the receiver.","Sites 0–1"));
  }
  return lesson(sim,p,events,edit,common?"One clock, two outcomes":"Which marked head wins?",
    common?"The input and the edit control the same physical read. A diagnostic run changes only one site.":
    "On a tape a0b the first one in phase zero wins. Changing the later tap has no effect when a is one.",
    {first,local,pin,rejects:local===null?null:rejects});
}

export function copy(p){
  const w=p.word;
  if(!/^[01]0[01]$/.test(w))throw Error("Enter 000, 001, 100 or 101.");
  const n=428,b=41*n,a=w[0]==="1",both=w==="101",live=a||w==="001";
  const read=both?55474:a?6578:6326,birth=a?6146:6326,ray=b+(both?39:a?42:43);
  const edit=a?[birth,ray+birth]:undefined;
  const sim=packedOrbit(sender(n,w),live?55800:900,-542,live?ray+read+540:b+540,changes(p,edit));
  const first=scan(sim,0,"01");
  check(first===(live?(a?55509:55795):null));
  const events=[at(sim,0,b+60,1,"Start","Same sender, much farther away",
    "Now phase one is marked. All original ones are at phase zero. Only a new copy can cause the source mark.","Input")];
  if(live){
    const sent=scan(sim,b,"01");
    events.push(at(sim,sent,b,2,"Send","The packet is already moving",
      "The sender commits when it sees which command will make a one. The append is still under way.","Sender"));
    if(a)events.push(at(sim,birth,ray+birth,1,"Write","A generated one arrives",
      "This raw site represents the first generated bit. Flip it in the diagnostic run and compare its later value."+
      (p.flip?" This run flips it right after sampling.":""),"Write"));
    const bit=sim.read(read,ray+read,1);
    check(bit===String(Number(both!==!!(edit&&p.flip))));
    events.push(at(sim,read,ray+read,1,"Read",a?"Read back the generated bit":"The new one is read immediately",
      p.flip&&a?"The later tap has changed. The detector packet continues undisturbed.":
      "The unedited source reaches its first marked command now. The raw cell is "+bit+" in this encoding.","Tap"));
    events.push(at(sim,first,0,2,"Alarm","A late report from an earlier decision",
      "The first 01 has the same timing even when the later read is reversed. A match after a read need not be caused by it.","Sites 0–1"));
  }else{
    events.push(at(sim,377,b+1,11,"Lock","The queue drains",
      "No command writes a one. This sender state prevents all future reports.","Shield"));
    events.push(at(sim,900,0,2,"Quiet","Silent forever","Every later receiver opening is also safe.","Sites 0–1"));
  }
  const result=lesson(sim,p,events,edit,"Does the later read matter?",
    "A flip at the write changes the later read on 100 and 101. It leaves the first stationary alarm unchanged.",
    {first,read:live?read:null,birth:live?birth:null});
  if(edit)result.comparison=read;
  return result;
}

const period="011110111010110",wall="011010111011110";
const turn=(w,i)=>w.slice(i)+w.slice(0,i);
const leftOf=j=>Array.from({length:15},(_,k)=>period[((j-2-k)%15+15)%15]).join("");

export function approach(p){
  const dot=p.mode==="bdot";
  if(dot?!/^(?:0|[1-9]\d{0,2}|1000)\/[01]$/.test(p.word):!/^(?:[1-9]\d{0,2}|1000)$/.test(p.word))
    throw Error(dot?"Enter a distance from 0 to 1000, then / and 0 or 1.":"Enter the number of periods from 1 to 1000.");
  const n=Number(p.word.split("/")[0]),j=15*n+(dot?77:1);
  const seed=dot?row(p.word.at(-1),j,leftOf(j),turn(period,j%15)):
    row(little(0x320436a0077c657c1n,67),j,wall,turn(period,7));
  const end=70*n+(dot?1421:0),edit=dot?[0,j]:undefined;
  const sim=packedOrbit(seed,end,-520,j+580,changes(p,edit));
  const first=scan(sim,0,"01"),active=!dot||(p.word.endsWith("0")!==!!p.flip);
  check(first===(active?end:null));
  const events=[at(sim,0,j,dot?1:8,"Start",dot?"One site in a repeating background":"A 67-cell patch",
    (dot?"Site "+j+" is normally high. A zero sends a disturbance west. Compare both runs by flipping this site.":
    "The same patch starts "+n+" periods east of the detector. It moves one period closer every seventy ticks.")+
    (p.flip?" The diagnostic flips this bit after the sample.":""),dot?"Input":"First 8 bits")];
  let vetoes=0;
  for(let t=6;t<end;t+=7){
    const z=sim.read(t,1,2);
    check(z[0]==="0"&&(z[1]==="0")===(t+1===first));
    if(z[1]==="1")vetoes++;
    if(t===6||t===end-8||t===end-1)
      events.push(at(sim,t,1,2,z==="00"?"Open":"Veto",z==="00"?"The veto drops":"Veto "+vetoes,
        "Site 1 requests a report with a zero. "+(z==="00"?"Site 2 is low too. The next tick must produce 01 at the detector.":
        "Site 2 stays high. The detector will miss again at the next tick."),"Sites 1–2"));
  }
  if(active&&n>1){
    for(const k of new Set([Math.ceil(n/2),1])){
      events.push(at(sim,end-70*k,15*k+1,8,"Front","Only "+k+" period"+(k===1?"":"s")+" left",
        "Follow the leading packet. Its first eight bits recur fifteen cells farther west after seventy ticks.","Front"));
    }
  }
  events.push(at(sim,end,0,2,active?"Alarm":"Quiet",active?"First 01 after "+vetoes+" vetoes":"A quiet periodic orbit",
    active?"The only observation required for detection is this pair, checked every tick.":
    "The untouched background repeats every seven ticks. Each request is blocked, forever.","Sites 0–1"));
  return lesson(sim,p,events,edit,"A veto every seven ticks",
    "The detector is stationary. Distance sets the delay. This family alone cannot compute a general stopping time.",
    {first,vetoes,requests:end/7});
}

// Run a two-bit inverse from the moving edge to the west, eight sites
// per lookup. The closure timetable has no access to the input pair.
const transfers=Uint16Array.from({length:1024},(_,v)=>{
  let a=(v>>>8)&1,b=v>>>9,data=0;
  for(let i=0;i<8;i++){
    data|=a<<i;
    [a,b]=[((v>>>i)&1)^(a|b),a];
  }
  return data+(a<<8)+(b<<9);
});
export function rail(n,tail=""){
  const start=n;
  n+=tail.length;
  let end=0;
  const data=new Uint8Array(Math.ceil(6*n/8)).fill(85);
  for(let t=n-1;t>=0;t--){
    let q=(t<start?t%7!==0:tail[t-start]==="1")?256:0;
    // One further alternating byte synchronizes all possible inputs.
    end=Math.min(data.length,end+1);
    for(let i=0;i<end;i++){
      const u=transfers[q+data[i]];
      data[i]=u;
      q=u&768;
    }
    while(end&&data[end-1]===85)end--;
  }
  return Array.from({length:6*n},(_,i)=>{
    const j=6*n-1-i;
    return (data[j>>>3]>>>(j&7))&1;
  }).join("");
}

export function collide(p){
  if(!/^(?:[0-9]|1[0-2])\/[01]{2}$/.test(p.word))throw Error("Use 0 to 12 periods, then / and two bits.");
  const [k,w]=p.word.split("/"),n=Number(k),j=15*n+152,other=j+30;
  const closed=p.mode==="bcut",stop=1912+70*n,end=3550+70*n;
  const head=closed?rail(stop):"";
  const cells=Array.from({length:other},(_,i)=>period[i%15]);
  cells[j-1]=1-w[0];cells[other-1]=1-w[1];
  const seed=row(head+cells.join(""),1-head.length,closed?"10":wall,turn(period,2));
  const edit=[0,other];
  const sim=packedOrbit(seed,end,-540,other+540,changes(p,edit));
  const first=scan(sim,0,"01"),a=w[0]==="1",b=(w[1]==="1")!==!!p.flip;
  const expected=a?(b?(closed?null:3549):1771):(b?1911:null);
  check(first===(expected===null?null:expected+70*n));
  const events=[point(sim,0,j,31,[0,30],"Start","Two sites, thirty cells apart",
    "A low cell introduces a disturbance. These two cells are the only input differences for this layout."+
    (p.flip?" This diagnostic flips the right input after the sample.":""),"Raw cells")];
  for(const [offset,side] of [[1771,"left"],[1911,"right"]]){
    const t=offset+70*n;
    if(first===t)break;
    events.push(at(sim,t,0,2,"Wait","No "+side+" report",
      "With only the "+side+" disturbance this tick would be the first match. "+
      (a&&b?"Here the two signals change one another's arrival time.":"This run lacks that isolated input."),"Sites 0–1"));
  }
  if(first===null&&closed)events.push(at(sim,stop,-5,6,"Close","The receiver closes",
    "The western boundary now prevents every later report. Both inputs used the same closing time.","Cutoff"));
  events.push(at(sim,first??end,0,2,first===null?"Quiet":"Alarm",
    first===null?"No stationary report":a&&b?"The two signals arrive late":"A single disturbance arrives",
    first===null?(closed?"The closing stripe permanently excludes the pair 01. With equal inputs the gated receiver stays silent.":
    "The unperturbed background repeats every seven ticks without reporting."):
    "The detector first matches now. "+(a&&b?"Both earlier individual arrival times passed in silence.":"The second perturbation is absent."),
    "Sites 0–1"));
  const result=lesson(sim,p,events,edit,closed?"XOR with a scheduled cutoff":"A delayed collision",
    closed?"The input bits do not set the closing time. Distance sets it.":"Compare 10 and 01 with 11. Two changes push the first hit past both single arrivals.",
    {first,closed,stop});
  result.comparison=(a?1771:1911)+70*n;
  return result;
}

// The truth table selects the western program. The two input bits
// enter only at the two eastern sites, over a thousand cells away.
const program=[
  0x7cbf97fa97fbbfn,0x7f5d2ffeefbfbfn,0x4bfd7fecbffbbfn,0x7effaef97ddfffn,
  0x6f5bbfe5ffbfbfn,0x6eeeffae97fbbfn,0x57fb5eeffdebffn,0x1277ffeaeffbbfn,
  0x5277ffeaeffbbfn,0x17fb5eeffdebffn,0x65ff77fa97fbbfn,0x6fbbe5feefbfbfn,
  0x57a4effd5febffn,0x7bfd7fecbffbbfn,0x245e5ffeefbfbfn,0x7bff97fa97fbbfn,
];
export function selected(p){
  const both=p.mode==="bpair";
  if(both?!/^(?:[0-9]|1[0-9]|20)\/(?:[0-9]|1[0-5])\/(?:2|17)\/[01]{2}$/.test(p.word):
    !/^(?:[0-9]|1[0-9]|20)\/(?:xor|xnor)\/[01]{2}$/i.test(p.word))
    throw Error(both?"Use distance 0 to 20, gate 0 to 15, site 2 or 17 and two bits. Separate with /.":
      "Use distance 0 to 20, xor or xnor and two bits. Separate with /.");
  const parts=p.word.toLowerCase().split("/"),n=Number(parts[0]),op=parts[1],w=parts.at(-1);
  const [a,b]=[...w].map(Number),j=1037+15*n,t=5901+70*n;
  const slot=both?Number(parts[2]):17,edit=[t,slot];
  const delay=both?55:53,read=t+delay,gate=both?Number(op):op==="xor"?3:12;
  const head=rail(t,little(both?program[gate]:gate===3?0x0fbfbffe177d45n:0x1fbfbffe177d45n,delay)+"0");
  const cells=Array.from({length:j+15},(_,i)=>period[i%15]);
  cells[j-1]=1-a;cells[j+14]=1-b;
  const seed=row(head+cells.join(""),1-head.length,"10",turn(period,2));
  const sim=packedOrbit(seed,read+34,-540,j+580,changes(p,edit));
  const first=scan(sim,0,"01"),u=sim.cell(t,2),v=sim.cell(t,17);
  check(u===Number(!a||b)&&v===Number(a===b));
  const index=(u+2*v)^(p.flip?(slot===2?1:2):0);
  check(first===((gate>>index)&1?read:null));
  const events=[point(sim,0,j,16,[0,15],"Load","Two sites, fifteen cells apart",
    "A low site represents a logical one. The inputs are "+a+" and "+b+". The western control is identical for all four inputs.","Raw inputs"),
    at(sim,6,1,2,"Wait","The first veto",
      "The repeating background blocks the first request. The pair at sites 0 and 1 has to stay quiet even while the input travels.","Sites 1–2"),
    point(sim,t,2,16,both?[0,15]:[15],"Read",both?"Implication and equality":"The equality bit",
      (both?"Site 2 holds "+u+" for a implies b. ":"")+"Site 17 holds "+v+" for a equals b."+
      (p.flip?" The diagnostic flips site "+slot+" just after this sample.":" Both inputs started over a thousand cells away."),
      both?"u · v":"a equals b"),
    at(sim,t+1,0,2,"Select",both?"Entry "+index+" of table "+gate:op.toUpperCase()+" selected",
      (both?"Use index u + 2v. Table "+gate+" has entries "+little(gate,4).split("").join(", ")+" in order.":
      "Choose whether to report equality or inequality.")+" The control is already in the initial row.","Detector")];
  events.push(at(sim,read,0,2,first?"Alarm":"Quiet",first?"First 01 at the origin":"No report, ever",
    first?"The fixed detector first matches "+delay+" ticks after the read.":
    "A closing pattern excludes all later reports. The proof also covers the diagnostic.","Sites 0–1"));
  const result=lesson(sim,p,events,edit,both?"Program the gate on two generated bits":"Read the result of a collision",
    "The gate reads at a fixed time set by distance. It cannot yet wait for an unknown command.",{first,u,v,index,gate});
  result.comparison=read;
  return result;
}
