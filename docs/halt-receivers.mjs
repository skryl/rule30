// The event labels explain an orbit. Every detector reads the cells
// produced by Rule 30, including any separate diagnostic run.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps,scan} from "./halt.mjs";
import {columns} from "./halt-lines.mjs";
import {common,seeds,west,switches,shore,coast} from "./halt-receiver-data.mjs";

const at=(sim,t,i,n,id,label,info,role)=>point(sim,t,i,n,taps(n),id,label,info,role);
const dock="011010111010000";
const tag=(sim,t)=>parseInt([...sim.read(t,1,23)].reverse().join(""),2);

export function generations(p){
  if(!/^(?:-|[01]{1,2}|00[01])$/.test(p.word))
    throw Error("Enter one or two bits, − for empty, or 001 and 000 to test the boundary.");
  const w=p.word==="-"?"":p.word;
  const shift=16*(age(w.slice(1))-1)+12*8**w.length*Number(w.startsWith("1"))-64;
  const raw=2*age(w);
  let strip=common;
  for(let i=0;i<raw;i++)strip^=(strip>>1n)|(strip>>2n);
  const seed=row(little(strip,1),-7503+raw-shift);
  const next=w.slice(1)+(w[0]==="1"?"1":"");
  const c1=16*age(next)-raw, c2=128*age(next.slice(1))-raw;
  const last=1024*age("1")-raw;
  const positive=w==="10"||w==="001",decoy=w==="000";
  const edit=positive?[c2,32]:undefined;
  const end=decoy?1022:positive?last:next[0]==="1"?c1:6415-raw;
  const sim=packedOrbit(seed,end,-610,620,changes(p,edit));
  const first=scan(sim,0,dock),altered=positive&&p.flip;
  const firstReal=edit?last:next[0]==="1"?c1:null;
  check(first===(decoy?1022:altered?null:firstReal));
  const events=[],start=-75+raw-shift;
  if(w)check(sim.cell(0,start)===1-Number(w[0]));
  events.push(at(sim,0,w?start:0,1,"Start",w?"Read the first bit of "+w:"Empty at the start",
    w?"The tap carries the complement of the head. "+(w[0]==="1"?"The first command appends a one.":"The first command deletes a zero.")+
      " Only a one at the second command of the repeating table is marked.":
    "There is no tag command to run. The fixed receiver still checks its cells on every tick.",w?"Tap 1":"Receiver"));
  if(w){
    const empty=!next,hit=next[0]==="1";
    check(sim.cell(c1,-7)===Number(empty));
    if(!empty)check(tag(sim,c1)===747&&sim.cell(c1,0)===Number(!hit));
    events.push(point(sim,c1,-7,22,[0,7],hit?"Alarm":empty?"Empty":"Miss",
      hit?"Tap 4 trips the alarm":empty?"The queue has emptied":"A zero misses the first trial",
      empty?"Site −7 is high. It rules out a real head even though the tap still carries a bit.":
      "Site −7 is low, so the head exists. The tape is "+next+". Site 0 stores the complement of the head. "+
      (hit?"The fifteen detector cells match for the first time.":"The fifteen cells do not match."),
      "Empty / tap"));
  }
  if(positive||decoy){
    check(sim.cell(c2,32)===Number(decoy));
    events.push(at(sim,c2,32,1,"Parent",decoy?"The last zero leaves":"A one writes another one",
      decoy?"The third command deletes the last zero. The source can never reach a mark now.":
      (w==="10"?"This is the one written by the first command.":"The third input letter is the only one left.")+
      " It appends a new one. "+(altered?"Flip this parent just after reading it.":"Follow the child back to site 0."),"Tap 7"));
    const status=tag(sim,end);
    if(!altered)check(status===(decoy?1737451:6390507));
    events.push(at(sim,end,0,24,decoy?"Decoy":altered?"Quiet":"Alarm",
      decoy?"The short test fires incorrectly":altered?"The child no longer triggers":"The new one reaches site 0",
      decoy?"The first fifteen bits match, but the queue is empty. The extra nine cells distinguish this false alarm from the real one on 10. Later ticks on 000 remain open.":
      altered?"The changed parent prevents all matches through this tick. This diagnostic gives no guarantee about later times.":
      "The first fifteen cells report for the first time. Sites 1–23 read 6390507, low bit first. This local signature identifies the late hit.","Window"));
  }else if(first===null){
    events.push(at(sim,end,0,15,"Quiet","Silent for every later tick",
      "This run has reached a repeating or closed condition. A Lean proof extends the finite replay to all future ticks.","Detector"));
  }
  return lesson(sim,p,events,edit,"Check the fixed word and the extra cells",
    "The plain detector uses sites 0–14. Compare 10 and 000 to see why the surrounding cells matter.",
    {first,qualified:decoy?null:first,signature:tag(sim,end),raw,shift});
}

export function remoteHead(p){
  if(!/^(?:0|[1-9][0-9]?)\/[01]1$/.test(p.word))throw Error("Use a distance from 0 to 99 followed by /11 or /01.");
  const n=Number(p.word.split("/")[0]),v=p.word.at(-2)==="1",a=9+13*n;
  const seed=row(little(v?0xdb36c78:0xd936c78,28),a,west);
  const edit=v?[786,a+796]:undefined;
  const sim=packedOrbit(seed,9710+26*n,-520,a+1410,changes(p,edit));
  const first=scan(sim,-2,"0011"),release=7597+(p.flip?2112:0);
  check(first===(v?release+26*n:null));
  const events=[at(sim,0,a+21,1,"Input","Only one of 28 cells changes",
    "This is tap 1, the first bit of "+p.word.slice(-2)+". The program appends a one at phase zero on a high head. The third phase is marked.","Tap 1")];
  const tick=v?770:6;
  events.push(at(sim,tick,a+tick+(v?16:14),1,"Read",v?"Read the last original one":"Read the surviving one",
    v?"The new queue is 11. Phase one removes the old one and leaves the generated one.":"The queue is now 1. Phase one removes it and leaves no third command.","Tap 4"));
  check(events[1].raw==="1");
  if(v){
    const pin=at(sim,...edit,1,"Head","The generated head reaches phase two",
      "The low tap encodes a one. "+(p.flip?"The diagnostic raises this cell after reading it.":"The detector is far to the west. The generated bit affects when the signal gets there."),"Tap 7");
    check(pin.raw==="0");
    events.push(pin);
    if(p.flip)events.push(at(sim,7597,-2+13*n,4,"Delay","The ordinary packet is missing",
      "Compare the same tick on the unmodified run. The sender has to wait longer to release the signal.","Sender"));
    if(n){
      const z=at(sim,release,-2+13*n,4,"Relay","The word leaves the sender",
        "Every extra stretch of 13 cells costs 26 ticks. Only the receiver at sites −2 through 1 can report.","Sender");
      check(z.raw==="0011");
      events.push(z);
    }
    events.push(at(sim,first,-2,4,"Alarm","The first 0011 at the receiver",
      p.flip?"The alarm is 2,112 ticks late. The change affected arrival time and still allowed a report.":"A real generated bit influenced a distant report. Try flipping it to see whether it was necessary for an eventual alarm.","Detector"));
  }else{
    events.push(at(sim,9,a-1,2,"Lock","The sender is already shielded",
      "The western region has entered a condition that prevents every later report. The source empties at tick 22.","Sender"));
    events.push(at(sim,sim.end,-2,4,"Quiet","The receiver stays silent",
      "All checked ticks avoid 0011 here. Closure of the shield proves that every later tick does too.","Detector"));
  }
  return lesson(sim,p,events,edit,"Return west on the 143-cell wall",
    "The moving tap identifies the command. The detector only reads four fixed sites.",{first,n});
}

const field=columns(13,0x13d6,0x1290,533);
export function fastest(p){
  if(!/^(?:[0-9]|1[0-2])\/(?:[1-9]|[1-9][0-9])$/.test(p.word))
    throw Error("Use phase 0 to 12 and 1 to 99 stations, separated by /.");
  const [phase,n]=p.word.split("/").map(Number),j=(phase+12)%13;
  const offset=41*phase,z=seeds[j],data=little(z,1);
  const seed=row(data,41*n+1,field.slice(offset)+field.slice(0,offset));
  const end=129*n+10-j;
  const sim=packedOrbit(seed,end,-520,41*n+550);
  const first=scan(sim,0,"01");
  const events=[at(sim,0,41*n+1,data.length,"Input","Launch in phase "+phase,
    "The western wall repeats every 533 sites. This little-endian seed is "+z+" in decimal. All remaining eastern cells are zero.","Seed")];
  const stops=[...new Set([1,2,Math.ceil(n/2),n-1,n])].filter(k=>k>0&&k<=n).sort((a,b)=>a-b);
  for(const k of stops){
    const t=129*k+10-j,x=41*(n-k);
    const q=at(sim,t,x,17,k===n?"Alarm":"Packet",k===n?"First 01 at the origin":"Station "+k+" regenerates the packet",
      "This station is at site "+x+". "+(k===1?"Phase "+phase+" requires "+t+" ticks for the first hop.":"The last hop took 129 ticks.")+
      " No eastern data can produce an earlier 01 here from this western phase.","Station");
    check(q.raw==="01101101101010000"&&scan(sim,x,"01")===t);
    events.push(q);
  }
  check(first===end);
  return lesson(sim,p,events,null,"First contacts on the periodic relay background",
    "Each interval spans 41 cells. The kernel proves that these are the earliest possible arrival times.",{first,n,phase});
}

const cold=j=>7185>>((j+3+13)%13)&1;
export function drum(p){
  if(!/^(?:0|[1-9][0-9]?)\/[01]$/.test(p.word))throw Error("Use 0 to 99 misses, then /1 for a launch or /0 for the quiet field.");
  const [n,b]=p.word.split("/").map(Number),x=13*n+26,t=91*n+87;
  const seed=row(String(b),x,taps(13).map(i=>cold(x-1-i)).join(""),taps(13).map(i=>cold(x+1+i)).join(""));
  const edit=[t,13],sim=packedOrbit(seed,t+95,-520,x+520,changes(p,edit));
  const first=scan(sim,-4,"11001");
  const events=[at(sim,0,x,1,"Input",b?"A single changed cell":"The undisturbed field",
    "A repeating field moves one site west in seven ticks. "+(b?"The high cell at site "+x+" starts a disturbance.":"No disturbance is present. Try raising the trial bit to launch a signal."),"Input")];
  for(let i=0;i<n;i++)check(!sim.cell(91*i+87,13));
  if(n)events.push(at(sim,t-91,12,2,"Miss","Trial "+n+" passes quietly",
    "The trial at site 13 remains low. Its western neighbor keeps following the background. The detector listens the whole time.","Pair"));
  const masked=at(sim,t-2,12,2,"Mask","A high neighbor masks site 13",
    "Site 12 is high, so the next value there ignores site 13. "+(b?"The early high bit cannot trigger the receiver yet.":"The eastern bit here is low."),"Pair");
  check(masked.raw==="1"+b);
  events.push(masked);
  const trial=point(sim,t,12,2,[1],"Trial","The neighbor is low",
    "Site 13 now controls the next value at site 12. "+(p.flip?
    b?"Clearing this site changes the next cell. The incoming disturbance can still deliver a report.":
      "This diagnostic raises the trial bit on the quiet field. No other cell changes.":b?"The incoming one can pass.":"The field stays undisturbed."),"Trial bit");
  check(trial.raw==="0"+b);
  events.push(trial,at(sim,t+1,12,1,"Read","Site 12 reads the complement",
    "The next row uses the tested bit. A diagnostic edit reverses this reading.","Neighbor"));
  check(first===((b||p.flip)?sim.end:null));
  events.push(at(sim,sim.end,-4,5,first?"Alarm":"Quiet",first?"First 11001 at the station":"The field stays silent",
    first?"The first report follows the trial by 95 ticks. "+(b&&p.flip?"Other cells in the incoming front suffice.":"No scheduled read was needed."):
      "The unmodified periodic field excludes this word at every site and time.","Receiver"));
  return lesson(sim,p,events,edit,"Check all five receiver cells continuously",
    "Trial times describe what reached site 13. They never switch the detector on or off.",{first,n,masked:masked.raw,trial:trial.raw,compareAt:t+1});
}

export function liveSwitch(p){
  if(!/^[01]\/(?:[0-9]|1[01])$/.test(p.word))throw Error("Use 0 or 1 and a diagnostic round from 0 to 11.");
  const [b,k]=p.word.split("/").map(Number),edit=[88*k+10,-63*k-4];
  const seed=row(little(switches,16*151)+b,-16*151);
  const sim=packedOrbit(seed,88*12,-1320,520,changes(p,edit));
  const events=[at(sim,0,0,1,"Input","Start with "+b,
    "Only this one cell distinguishes the two starting rows. Each round reads the previous result and moves 63 sites west.","State")];
  let value=b,states=String(b);
  for(let i=0;i<12;i++){
    const x=-63*i,t=88*i+10;
    const pair=sim.read(t,x-6,3);
    check(pair===String(value)+(1-value)+"1");
    const clear=!!p.flip&&i===k;
    if(!i||i===k){
      events.push(point(sim,t,x-6,3,[0,1,2],i===k?"Test":"NAND","Round "+i+" generates "+pair,
        "The first two cells are a switch and its complement. The last is the datum."+
        (clear?" Clear only that datum now.":value?" The enabled gate reads the datum.":" The switch masks the datum."),"Switch / data"));
    }
    value=1-(value&Number(!clear));
    const after=at(sim,t+78,x-63,1,"State","The next state is "+value,
      "NAND of "+pair[0]+" and "+(clear?"0":"1")+" gives "+value+". This result sets the next switch."+
      (clear?(pair[0]==="1"?" Every later switch has changed.":" The edit was masked."):""),"State");
    check(after.raw===String(value));
    events.push(after);states+=after.raw;
  }
  return lesson(sim,p,events,edit,"Watch twelve rounds of an infinite run",
    "Each NAND result supplies both switch cells of the next gate. The proof covers any round and any later read.",{states});
}

import {stationaryInverse as rewind} from "./kernel.mjs";

// The period-15 field is indexed outwards from site one.
const ether="011110111010110";
function fieldRows(width){
  const all=[Uint8Array.from("0"+ether,Number).slice(0,15)];
  for(let i=1;i<7;i++){
    const prev=all.at(-1);
    all.push(prev.map((b,j)=>prev[(j+14)%15]^(b|prev[(j+1)%15])));
  }
  return all.map(w=>Uint8Array.from({length:width+1},(_,i)=>w[i%15]));
}

function programStrip(word,n,twist){
  const width=15*(n+(twist?4:3)),walls=fieldRows(width);
  let x=walls[0].slice();
  function pull(ticks,bound){
    for(let d=ticks-1;d>=0;d--){
      const prev=walls[d%7].slice();
      for(let i=bound;i>1;i--)prev[i-1]=x[i]^(prev[i]|prev[i+1]);
      x=prev;
      bound--;
    }
  }
  if(twist){
    let r=336*(word.length+1);
    for(const op of [...word].reverse()){
      pull(280,15*r);
      x.set([...little(glyphs[op],30)].map(Number),15*(r+3)+1);
      r+=5;
    }
    pull(56,15*n);
  }else{
    let r=168*(word.length+1)+3;
    for(const b of [..."0"+word].reverse()){
      pull(b==="1"?56:140,15*r-12);
      if(b==="1")x[15*r+18]^=1;
      r+=2;
    }
  }
  x.set([...little(0x77c657c1,38)].map(Number),15*(n+(twist?1:0))+1);
  return x.subarray(1).join("");
}

export const glyphs={"0":0x30c935de,"I":0x2bc7d974,"X":0x076035de,"1":0x1a63fc80};
const selectors=[2061475241468,2189526040572,1909816295420,1094923943932,
  2059298979836,2194435571708,1924036287996,1090014412796];
function load(word,n,gateTime,bits,end,isTwist,flips){
  const drive="0111111".repeat(Math.ceil(gateTime/7)).slice(0,gateTime)+bits+"0";
  // Only the cone of the displayed sites is needed from the long western strip.
  const left=rewind(drive,"10",end+552);
  const seed=row(left+programStrip(word,n,isTwist),1-left.length,"10",ether);
  return packedOrbit(seed,end,-520,15*(n+4)+550,flips);
}

export function twist(p){
  if(!/^[01IXix]{1,6}$/.test(p.word))throw Error("Use one to six operations. 0 clears, I keeps, X toggles and 1 sets.");
  const word=p.word.toUpperCase(),m=word.length,n=336*(m+1)+5*m;
  const t=56+280*m+70*336*(m+1)+14;
  const k=word.indexOf("I"),edit=k<0?undefined:[84+280*k,15*(n-5*k)-1];
  const sim=load(word,n,t,little(5,6),t+64,true,changes(p,edit));
  const events=[at(sim,0,15*(n+1)+1,8,"Start","Load "+word+" and start from zero",
    "Each command takes 280 ticks. Its two table cells say what to do for states zero and one. The previous result selects one of them.","Front")];
  let state="0",states=state;
  const names={"0":"Clear",I:"Keep",X:"Toggle","1":"Set"};
  for(let i=0;i<m;i++){
    const tick=56+280*i,j=15*(n-5*i),op=word[i];
    const raw=sim.read(tick,j-29,33);
    check(raw.slice(0,30)===little(glyphs[op],30)&&raw[32]===state);
    const pair=raw[21]+raw[27],next=pair[Number(state)];
    events.push(point(sim,tick,j-29,33,[21,27,32],"Gate",names[op]+" the bit at step "+(i+1),
      "The table is "+pair+". With input "+state+", the "+(state==="0"?"first":"second")+" entry supplies "+next+" before any intervention. These three cells are on the same row.","Table / state"));
    if(i===k){
      const copy=at(sim,...edit,1,"Copy","The computed bit appears at a new site",
        "This cell holds "+state+" after 28 ticks. "+(p.flip?
        "Invert it now on this copy. The next step gets "+(1-Number(state))+" instead.":
        "Try flipping it. The remaining instructions will still execute at the same times."),"Stored bit");
      check(copy.raw===state);
      events.push(copy);
    }
    state=p.flip&&i===k?String(1-Number(next)):next;
    states+=state;
  }
  const final=at(sim,56+280*m,15*(n-5*m)+3,1,"State","Final register "+state,
    "The register has read "+states.split("").join(" → ")+". Its last value travels west toward a fixed detector.","Stored bit");
  check(final.raw===state);
  const first=scan(sim,0,"01");
  check(first===(state==="1"?t+6:null));
  events.push(final,at(sim,t,1,7,"Read","The signal reaches the receiver",
    "The seven bits here record the final state. The same output selector is installed for every program of this length.","Incoming"),
    at(sim,t+6,0,2,first?"Alarm":"Quiet",first?"First 01 at the origin":"No alarm",
      first?"The last state was one. The two sites have just reported it.":"The last state was zero. The receiver stays silent forever.","Detector"));
  return lesson(sim,p,events,edit,"Reuse a computed bit",
    "The installer packs a finite list of operations. The physical orbit computes the intermediate states.",{states,first});
}

export function torch(p){
  if(!/^[01]{1,6}\/[0-7]\/[0246]$/.test(p.word))
    throw Error("Use 1–6 bits / target / gate. Choose gate 0, 2, 4 or 6.");
  const [word,target,selector]=p.word.split("/"),k=Number(target),gate=Number(selector);
  if(k>word.length+1)throw Error("Choose a target no larger than the length plus one.");
  const n=170*(word.length+1)+3,t=70*n-5-84*k;
  const sim=load(word,n,t,little(selectors[gate],41),t+96,false);
  const events=[at(sim,0,15*n+1,8,"Start","Compare "+word+" with target "+k,
    "A one takes 56 ticks. A zero takes 140. Each one therefore gains 84 ticks. The left side holds the target and the gate.","Front")];
  let s=0,now=140,j=15*(n-4)+18;
  for(const bit of word){
    const high=bit==="1",value=Number(!high);
    const cell=at(sim,now,j,1,"Command","Read "+bit+" at site "+j,
      "The low cell encodes a one. A high cell encodes a zero. The tag program reads this instruction in phase "+(27+15*value)+".","Inverted bit");
    if(high)s++;
    const pair=at(sim,now+55,j-17,2,"Pair","The next pair selects the delay",
      (high?"00 sends this record on immediately.":"01 adds 84 ticks.")+" The tag phase here is "+(375+15*value)+". So far the net gain is "+(84*s)+" ticks.","Pair");
    check(cell.raw===String(value)&&pair.raw==="0"+value);
    events.push(cell,pair);
    now+=high?56:140;
    j-=30;
  }
  const first=scan(sim,0,"01");
  check(first===(s>k?70*n-84*s:gate&(s===k?2:4)?t+41:null));
  if(s<=k)events.push(at(sim,t,1,7,"Read",s===k?"The count is on target":"The count is short",
    "The gate accepts a tie if it contains 2 and a short count if it contains 4. Gate 6 accepts both. Gate 0 rejects both.","Readout"));
  events.push(at(sim,first??t+41,0,2,first?"Alarm":"Quiet",first?"First 01 at the origin":"Silent forever",
    s>k?"The signal arrives before the gate. Every gate accepts this case.":
    "The gate "+(first?"accepts":"rejects")+" this count. Change the selector to try a different test with the same command strip.","Detector"));
  return lesson(sim,p,events,null,"Read a count from a travel time",
    "The physical detector checks two cells throughout. The count explains the arrival time.",{first,s,k,gate});
}

export function lane(p){
  if(!/^(10|00)$/.test(p.word))throw Error("Choose 10 for the generated mark or 00 for the empty queue.");
  const positive=p.word==="10",fire=positive&&!p.flip;
  const t=63810,b=t-13,ring=little(0x65716a7a3,36);
  const data=shore+little(0xedf3e,21)+ring.repeat(Math.ceil(2*t/36)).slice(21,2*t)+p.word[0];
  const seed=row(data,-shore.length,"0",ring.slice(1)+ring[0]);
  const edit=positive?[t-4,b+16]:undefined;
  const sim=packedOrbit(seed,t+(fire?24+3*129:13),-540,t+560,changes(p,edit));
  const events=[at(sim,0,17,1,"Start",positive?"A one writes a one":"The trial starts the same way",
    "Coordinates here are relative to site 2,552,946. Only the far cell at +127,620 changes between inputs. "+
    (positive?"Tap 1 is a different cell. It starts the first write.":"The source on 00 empties at tick 486. The highlighted cells just compare the same sites and times as 10."),"Tap 1")];
  events.push(at(sim,6930,6942,1,"Pass",positive?"The original zero passes":"The same low cell",
    positive?"Tape 01 starts with zero. The marked slot passes without a report.":"This cell agrees on both rows. Only 10 has an active command here.","Tap 4"),
    at(sim,7362,7369,1,"Parent",positive?"A generated one writes again":"The same high cell",
    positive?"The surviving one came from the first write. Its child will reach the marked slot.":"The high bit remains visible even though the source has emptied.","Tap 7"));
  check(events.map(e=>e.raw).join("")==="101");
  if(positive){
    const parent=at(sim,...edit,1,"Test","A final chance to stop the mark",
      p.flip?"Raise this one cell on a copy. The parent is four ticks from delivering the mark.":
        "This zero is on the ray affected by the earlier write. Try flipping only this cell.","Parent ray");
    check(parent.raw==="0");
    events.push(parent);
  }
  const gate=point(sim,t,b+1,24,[12],"Child",fire?"The child reaches the marked slot":"The launch is blocked",
    fire?"The marked bit is one. Watch the 24 cells around it produce a westbound packet.":
      "The bit is zero. These 24 cells drive the station into a condition that prevents any later report.","Head");
  const field=parseInt([...gate.raw].reverse().join(""),2);
  check(field===(fire?0xa23800:positive?0xa8c800:0xa3e800));
  events.push(gate);
  if(fire){
    for(let i=0;i<=3;i++){
      const hop=at(sim,t+24+129*i,b+1-41*i,16,i?"Hop":"Launch",i?"Regeneration "+i:"A packet heads west",
        i===3?"The complete run crosses 63,823 intervals. The first 01 at absolute sites 0 and 1 is at tick 8,297,001. This preview ends at the third hop.":
        "The same sixteen bits move 41 cells west every 129 ticks. The receiver is already listening.","Packet");
      check(hop.raw===little(0xadb,16));
      events.push(hop);
    }
  }else{
    const lock=at(sim,t+13,b+1,11,"Lock","The station locks",
      "The western side now stays quiet for any data arriving from the right. Lean proves that 01 never reaches the absolute detector.","Lock");
    check(lock.raw===little(positive?604:1884,11));
    events.push(lock);
  }
  return lesson(sim,p,events,edit,"Follow one child to the return path",
    "The animation covers the launch and up to three hops. A separate full scan checks the fixed detector.",
    {field,launch:fire?t+24:null,provedArrival:fire?8297001:null});
}

export function retry(p){
  if(!/^(?:0|[1-9][0-9]?)\/[01]{2}$/.test(p.word))throw Error("Enter distance 0–99, then / and any two bits.");
  const [dist,w]=p.word.split("/"),n=Number(dist),a=9+13*n;
  const z=0x1e5f68ec78n^(BigInt(w[0])<<32n)^((1n-BigInt(w[1]))<<(w[0]==="1"?24n:21n));
  const seed=row(little(z,37),a,west);
  const edit=w==="01"?[790,a+804]:w==="11"?[0,a+32]:undefined;
  const track=w==="11"&&p.flip?"01":w;
  const sim=packedOrbit(seed,4528+26*n,-540,a+5100+26*n,changes(p,edit));
  const first=scan(sim,-2,"0011"),late=w==="01"&&p.flip;
  const base={"00":null,"01":late?4528:4451,"10":194,"11":205}[track];
  check(first===(base===null?null:base+26*n));
  // This second instrument tracks a moving window after each diagnostic
  // change. The primary detector below always reads absolute sites −2..1.
  let tagFirst=null;
  for(let tick=0;tick<=sim.end;tick++){
    const start=a+11+tick;
    let val=parseInt([...sim.read(tick,start,22)].reverse().join(""),2);
    if(p.flip&&edit?.[0]===tick)val^=1<<(edit[1]-start);
    if((val&16383)===0x1420||(val>>14)===0xaf){tagFirst=tick;break;}
  }
  check(tagFirst===(late||track==="00"?null:track==="01"?790:0));
  const initial=point(sim,0,a+11,22,[21],"Start",w[0]==="0"?"Phase zero misses":"Phase zero sees a one",
    "A moving reader follows these 22 cells. A separate alarm watches four fixed cells. "+
    (track!==w?"Changing this head gives exactly the initial row for 01.":"The high eight cells match the moving test when the original head is one."),"Tap 1");
  const events=[initial];
  if(track[0]==="0"){
    const c=at(sim,6,a+27,1,"Write",track==="01"?"The second command writes one":"The second zero empties the queue",
      "This high or low tap is the last original letter. "+(track==="01"?"Its write supplies the next letter.":"There can be no further command."),"Tap 4");
    check(c.raw===track[1]);events.push(c);
    if(track==="01"){
      const e=point(sim,790,a+801,22,[3],"Retry","Back to phase zero with a generated one",
        "The low 14 bits match the moving test here. The highlighted zero encodes a generated one. "+
        (late?"After the flip the moving test never succeeds. The fixed alarm still fires.":"The marked slot now succeeds."),"Tap 7");
      check(e.value==="0"&&e.raw.startsWith(little(0x1420,14)));events.push(e);
    }
  }
  events.push(at(sim,first??sim.end,-2,4,first?"Alarm":"Quiet",first?"The fixed word first appears":"The receiver stays silent",
    first?late?"The fixed alarm is 77 ticks late. The edited moving reader remains silent forever.":
      "The detector watches only these cells. Every extra stretch adds 26 ticks of travel.":
      "The detector has avoided 0011 on every tick. The proof excludes any later report.","Detector"));
  return lesson(sim,p,events,edit,"Retry the same marked instruction",
    "Two commands repeat. A generated one can make a later visit succeed after the first misses.",{first,track,tagFirst});
}

export function growing(p){
  if(!/^[01]{2}$/.test(p.word))throw Error("Enter 00, 01, 10 or 11.");
  const [a,b]=[...p.word].map(Number),pin=a?12:11;
  const ring=little(0x65716a7a3,36),z=0xedf3e^((1-a)<<17)^(b<<pin);
  const seed=row(little(coast,78600)+little(z,21),-78600,"0",ring.slice(21)+ring.slice(0,21));
  const edit=p.word==="10"?[6930,6942]:undefined;
  const veto=!!(edit&&p.flip),fire=!!edit&&!veto,gate=63797;
  const sim=packedOrbit(seed,fire?63834:63810,-14400,64500,changes(p,edit));
  const first=point(sim,0,pin,18-pin,[17-pin,0],"Input","Load "+p.word+" at the first two taps",
    "The first bit is at +17. The next bit is stored inverted at +"+pin+". Coordinates are relative to site 2,552,946. "+
    (a?"This head writes a one.":"This head deletes a zero."),"Head / inverse");
  check(first.value===String(a)+(1-b));
  const second=at(sim,a?6930:54,(a?6930:54)+pin,1,"Read",b?"Begin a thirteen-letter write":"Delete the original zero",
    veto?"Invert this one bit after it is read. This diagnostic copy will lock.":
    b?"Instruction 1 appends 0011011000101. This write is still in progress when the distant gate locks.":
    a?"The tape is 01. Deleting the zero leaves the one from the first write.":"The tape empties at tick 486. No marked instruction is possible.","Tap 4");
  check(second.raw===String(b));
  const header=at(sim,17,61,15,"Table","Read the fifteen program bits",
    "The first and last ones are single-letter appendants. The thirteen middle bits form the long write. The program shape specifies four more empty words. This is a reader annotation.","Table");
  check(header.raw==="100110110001011");
  const events=[first,header,second];
  if(fire){
    const e=at(sim,7362,7369,1,"Parent","The generated letter writes a child",
      "Instruction 2 sees a one from the first write. Its child will be the only letter in the queue.","Tap 7");
    const mark=at(sim,63810,63810,1,"Mark","Instruction 3 reads the child",
      "The source is marked now. The fixed detector at absolute sites 0 and 1 is still quiet.","Tap 10");
    const hop=at(sim,63834,gate+1,16,"Launch","A packet starts the return",
      "At this station the 16-bit packet is ready. After 63,823 intervals it produces the first 01 at absolute sites 0 and 1 on tick 8,297,001. The preview stops at launch.","Packet");
    check(e.raw==="1"&&mark.raw==="1"&&hop.raw===little(0xadb,16));
    events.push(e,mark,hop);
  }else{
    const [n,x]=veto?[1675,1366]:a?[1891,1644]:[1879,1959];
    const lock=at(sim,63810,gate-41*n+1,11,"Lock","A station closes the return path",
      (veto?"The single change prevents any report.":b?
        "The source keeps growing. After 7 + 14m commands it has "+(a?10:8)+" + 14m letters, and every visit to instruction 3 sees zero.":
        "The source emptied long ago.")+" These eleven bits keep the detector silent forever.","Lock");
    check(lock.raw===little(x,11));
    events.push(lock);
  }
  return lesson(sim,p,events,edit,"Compare a returning mark with a growing queue",
    "The source uses seven instructions. Only a one at instruction 3 counts. One prepared interval covers all four installed inputs.",
    {launch:fire?63834:null,provedArrival:fire?8297001:null,grows:!!b});
}
