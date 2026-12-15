// Fixed spatial tests and moving probes on exactly evolved light cones.
// Launch data are for the annotations and the independent comparison only.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps} from "./halt.mjs";
import {columns} from "./halt-lines.mjs";
import {glyphs} from "./halt-receivers.mjs";
import {forkWest,runwayWest} from "./halt-trial-data.mjs";

const at=(sim,t,i,n,id,label,info,role)=>point(sim,t,i,n,taps(n),id,label,info,role);
function observe(sim,site,pattern){
  const found=[];
  for(let t=0;t<=sim.end;t++)if(sim.read(t,site,pattern.length)===pattern)found.push(t);
  return found;
}
const plate=(0x616731d99ced277392fc8e7f03e9c0c217n).toString(2).padStart(137,"0");
export function runwayBits(w){
  const a=w[0]==="1",b=w[1]!=="0";
  let x=0x1e5f68ec78n^(a?1n<<32n:0n)^(b?0n:1n<<(a?24n:21n));
  if(w.length<2)x^=512n;
  if(!w)x^=1024n;
  return x;
}
function direct(w,pad){
  return row(little(0xaa9c7f2a,32)+little(pad,10)+little(runwayBits(w),37),0,plate);
}
function choose(d,options){
  if(d&&!options[Number(d)])throw Error("Choose a diagnostic available for this tape.");
  const id=Number(d)||Math.max(0,...Object.keys(options).filter(k=>options[k]).map(Number));
  return [id,options[id]];
}

export function duetWord(p){
  if(!/^[01]{2}(?:\/[123])?$/.test(p.word))throw Error("Enter two bits. Add /1 for the first head, /2 for the writer or /3 for the child.");
  const [w,d]=p.word.split("/"),a=w[0]==="1",b=w[1]==="1";
  const write=a?[2,68]:[6,69],child=[a?786:790,846];
  const [sel,edit]=choose(d,{1:a?[0,74]:null,2:b?write:null,3:b?child:null});
  const sim=packedOrbit(direct(w,224),3465,-520,1400,changes(p,edit));
  const alarm="1011000100000",hits=observe(sim,292,alarm);
  const flip=p.flip&&edit?sel:0,early=a&&flip!==1,late=b&&(!flip||flip===1);
  check(hits.join()===[...early?[221]:[],...late?[2936]:[]].join());
  const events=[at(sim,0,74,1,"First",a?"The first head is marked":"The first trial misses",
    "The marked slot deletes the first letter. The second letter controls a later write. "+
    (flip===1?"Change site 74 now. The first report disappears.":"Sites 292–304 listen continuously."),"First head")];
  if(flip!==1||b){
    const [u,j]=flip===1?[6,69]:write;
    const writer=at(sim,u,j,1,"Write",b?"The second slot writes one":"A zero leaves the queue empty",
      (flip===1?"The change turns 11 into the ordinary 01 input. ":"")+
      (u===2?"This tap has inverted polarity. ":"This tap stores the head directly. ")+
      (flip===2?"Flip the writer now.":"The detector uses the same word for both trials."),"Writer");
    check(writer.raw===String(Number(b!==(u===2))));
    events.push(writer);
  }
  events.push(at(sim,221,292,13,"Early",early?"The first report":"No early report",
    early?"The detector matches. Let the tag sequence continue past this first success so we can test whether a second report gets through.":
    "The thirteen cells miss. We keep comparing this same window to "+alarm+" at every tick.","Receiver"));
  if(b){
    const t=flip===1?790:child[0];
    const event=at(sim,t,846,1,"Child",flip===2?"Check the old launch site":"The written one returns",
      flip===2?"This is the original child’s position. The edited run need no longer encode a valid queue.":
      "A low tap means one. The marked slot now reads a generated head at site 846. "+
      (flip===3?"Raise that one physical cell just after this reading.":"The second report still has to reach the receiver."),"Child");
    if(flip!==2)check(event.raw==="0");
    events.push(event);
  }
  events.push(at(sim,2936,292,13,"Late",late?"The generated mark reports":"No late report",
    late?"The thirteen cells match exactly. This report survives changing the first marked head on 11.":
    "A successful write and read are both needed for a late report on the positive inputs tested here.","Receiver"));
  events.push(at(sim,3465,292,13,"Closed","The listening window closes",
    "The periodic background has covered the entire detector. All 137 phases exclude its word. "+
    (hits.length?"All reports occurred at "+hits.join(" and ")+".":"This run has no report at any time."),"Receiver"));
  return lesson(sim,p,events,edit,"Two independent marked visits",
    "Each edit changes a single site after it is read. The detector is always at 292–304.",
    {first:hits[0]??null,hits,compareAt:sel===1?221:2936});
}

export function runway(p){
  if(!/^(?:-|[01]{1,2})(?:\/[1-5])?$/.test(p.word))throw Error("Use − or up to two bits. Optionally choose a diagnostic with /1 to /5.");
  const [input,d]=p.word.split("/"),w=input==="-"?"":input,a=w[0]==="1";
  const options={"1":{1:[0,74],2:[98,164]},"01":{2:[6,69]},"11":{2:[770,836]},
    "10":{1:[0,74],2:[770,836],3:[818,878],4:[7090,7140],5:[770,830]}};
  const [sel,change]=choose(d||(w==="10"?"4":null),options[w]||{});
  const canal=p.mode==="qcanopy",offset=canal?1357016:0;
  const edit=change?[change[0],change[1]+offset]:undefined,changed=edit&&p.flip;
  const inputSeed=direct(w,0);
  let upper=inputSeed.data.slice(42);
  if(w.length===1)upper=little(BigInt("0b"+[...upper].reverse().join(""))^512n^76n,37);
  const seed=canal?row(little(runwayWest,66296)+upper,offset+42-66296):inputSeed;
  const sim=canal?packedOrbit(seed,33791,offset-650,offset+7700,changes(p,edit)):
    packedOrbit(seed,28644,-520,7700,changes(p,edit));
  const pattern="1010001110011100",hits=canal?[]:observe(sim,2578,pattern);
  const arrival={"1":3190,"01":2779,"11":5118,"10":27326}[w];
  if(!canal)check(hits.join()===(arrival&&!changed?String(arrival):""));
  const events=[];
  function read(t,x,id,label,text,raw){
    const after=changed&&t>edit[0],here=changed&&t===edit[0]&&x+offset===edit[1];
    const e=at(sim,t,x+offset,1,id,after?"Inspect the original "+id.toLowerCase()+" site":label,
      after?"This is a diagnostic copy. The old coordinates remain visible even if they no longer describe a tag instruction.":
        text+(here?" Change this cell after taking the reading.":""),id);
    if(!after)check(e.raw===String(raw));
    events.push(e);
  }
  if(!w)events.push(at(sim,0,74+offset,1,"Empty","No command can start",
    "The length encoding says empty. A value at the data tap alone cannot authorize a read.","Tap"));
  else read(0,74,"Input",a?"The first letter writes a one":"The first letter writes nothing",
    "The first slot removes the head. "+(a?"It appends a one.":"A zero causes no append.")+" Only the second slot can mark.",Number(a));
  if(w==="00"||w==="01"){
    read(6,69,"Second",w==="01"?"The marked slot reads a one":"The marked slot misses",
      "A one here marks the computation. This read consumes the last original letter.",w[1]);
  }else if(w==="1"){
    read(98,164,"Second","The first write supplies the mark",
      "The input contained one letter. This new one was generated by the command at tick 0.",1);
  }else if(w==="11"){
    read(770,836,"Second","The remaining input letter marks",
      "The read tap has inverted polarity. Its zero means the second slot has read one. This is the first mark.",0);
  }else if(w==="10"){
    const birth=sel===5;
    read(770,birth?830:836,birth?"Birth":"Miss",birth?"The first write is present":"The marked slot misses",
      birth?"Site "+(830+offset)+" holds the generated parent while site "+(836+offset)+" reads the original zero.":
        "The new tape is 01. The high tap encodes zero, so the first marked trial misses. The one came from the first write.",1);
    read(818,878,"Parent","The written one writes another",
      "A low tap is a one on this read. The first slot consumes the parent and appends its child.",0);
    read(7090,7140,"Child","The grandchild is marked",
      "The low cell now means one at the marked slot. The detector is still far away at "+(canal?"sites 0 and 1.":"sites 2578–2593."),0);
  }
  if(canal)return followCanal(sim,p,w,sel,edit,events);
  if(arrival)events.push(at(sim,arrival,2578,16,"Window",changed?"The expected report is missing":"All sixteen cells match",
    changed?"The changed cell prevents the original signal. Continue watching for any later match.":
    "This is the first match at the fixed window. The scan ran every tick from zero, independently of the command annotations.","Receiver"));
  events.push(at(sim,28644,2578,16,"Closed","The front has passed the detector",
    "The periodic region now covers all sixteen cells. No later phase can produce the word. "+
    (hits.length?"The only match was at tick "+hits[0]+".":"No match occurred at any earlier tick."),"Receiver"));
  return lesson(sim,p,events,edit,"One physical window for seven tapes",
    "The command dates describe the original run. The detector reads only the sixteen cells.",
    {first:hits[0]??null,hits,compareAt:arrival??28644});
}

// Fork shows the region around the moving head. The first match at
// absolute sites 0 and 1 is given by the all-time relay theorem.
export function fork(p){
  if(!/^[01]{2}(?:\/[1-4])?$/.test(p.word))throw Error("Use two input bits. On 10 select /1, /2, /3 or /4 to choose the altered site.");
  const [w,d]=p.word.split("/"),[a,b]=[...w].map(Number),q=328798;
  const upper=0x4449d07^((1-a)<<22)^(b<<17);
  const seed=row(little(forkWest,14600)+little(upper,27),q-14600);
  const secondary=a?770:6;
  const [id,edit]=choose(d,w==="10"?{1:[770,q+787],2:[770,q+777],3:[818,q+825],4:[7090,q+7090]}:
    b?{1:[secondary,q+secondary+17]}:{});
  const first={"00":null,"01":1036049,"11":1036192,"10":1063869};
  const changed=p.flip&&edit;
  const [used,delay,code]=changed&&w!=="11"?
    (w==="01"?[207,1,0x55c]:[null,[187,8,0x45c],[187,8,0x45c],[181,1,0x45c],[1,194,0x5c]][id]):
    {"00":[209,12,0x55c],"01":[216,55,0xadb],"11":[215,69,0xadb],"10":[1,140,0xadb]}[w];
  const station=41*(8192-used),time=7090+delay,live=code===0xadb;
  const sim=packedOrbit(seed,time+(live?258:0),q-2550,q+7650,changes(p,edit));
  const arrival=live?time+129*(8192-used):null;
  if(live)check(arrival===first[w]);
  const event=point(sim,0,q+17,6,[5,0],"Tape","Two literal input cells",
    "Read site "+(q+22)+" first and "+(q+17)+" second. Only these two sites vary across all inputs. The same western strip is already in place.","Tape");
  check(event.value===w);
  const events=[event];
  const birth=w==="10"&&id===2;
  events.push(at(sim,secondary,q+secondary+(birth?7:17),1,birth?"Birth":"Second",
    birth?"Inspect the new parent":b?"The first trial marks":"A zero misses",
    (birth?"The new one sits ten sites west of the original second letter.":
    b?"A one reaches the marked slot. The timing of the report alone cannot tell us if this read was necessary.":
    a?"The new tape is 01. This trial reads zero, leaving a generated one.":"This consumes the final zero. The run never marks.")+
    (changed&&edit[0]===secondary?" Flip this cell now.":""),"Moving tap"));
  if(w==="10"){
    events.push(at(sim,818,q+825,1,"Parent","Inspect the generated parent",
      changed&&edit[0]<818?"This site is the original parent tap. Earlier edits can change what arrives here.":
      "The first write is read back. On a one the parent writes its own child."+(changed&&id===3?" Change this read to zero.":""),"Tap 7"));
    events.push(at(sim,7090,q+7090,1,"Child","Inspect the second generation",
      changed&&id!==4?"The earlier edit changes the original child tap to zero.":
      "This is the first marked head on the ordinary 10 run."+(changed?" Change the child and see whether the packet starts.":""),"Tap 10"));
  }
  const entry=at(sim,time,station+1,live?16:11,"Relay",live?"A packet is ready":"A permanent lock",
    live?(changed?"The 11 packet survives removal of the marked head. It enters the same station at the same time.":
      "These sixteen sites form the relay packet. It reproduces 41 cells west every 129 ticks."):
      "The eleven-cell lock keeps the permanent receiver silent. The proof allows every later continuation from the east.","Station");
  check(entry.raw===little(code,entry.raw.length));
  events.push(entry);
  if(live)for(const k of [1,2]){
    const next=at(sim,time+129*k,station-41*k+1,16,"Hop"+k,"The packet returns "+41*k+" cells west",
      "The preview shows the start of the relay. The proof carries the signal through all "+(8192-used)+
        " hops. The first 01 at absolute sites 0 and 1 occurs at tick "+arrival.toLocaleString("en-US")+".","Station");
    check(next.raw===entry.raw);
    events.push(next);
  }
  return lesson(sim,p,events,edit,"Follow the start of a million-tick return",
    "Only the launch region is simulated here. The exact receiver time follows from the verified relay.",
    {arrival,station,time,compareAt:time});
}

export function diagonal(p){
  if(!/^[01]$/.test(p.word))throw Error("Choose row 0 or 1.");
  const high=Number(p.word),z=0x1604073|(high<<2);
  const seed=row(little(z,25)),phase=high?308:44,wall=columns(13,0x13d6,0x1290,533);
  const sim=packedOrbit(seed,22,-520,560);
  const events=[];
  for(let t=0;t<=22;t++){
    const x=phase-40*t;
    const ref=[2,1].map(j=>wall[(j-x+533)%533]).join("");
    const got=sim.read(t,t,2);
    check((got===ref)===(t<=21));
    if([0,5,10,15,21,22].includes(t)){
      events.push(point(sim,t,t,3,[0,1],"Pair"+t,t===22?"The pair breaks away":t===21?"The last matching row":"Follow moving columns "+t+" and "+(t+1),
        "The background at phase "+phase+" predicts "+ref+" here. Rule 30 produces "+got+". "+
        (t===0?"Choose the other row to change just site 2. The two rows use different reference phases.":
          t===22?"A Lean proof rules out one more update for every pair of starting phases.":"The two samples move one cell east per tick."),
        "Pair"));
    }
  }
  return lesson(sim,p,events,null,"A sharp limit for two moving rays",
    "This compares two rows. Neither is being used as a halt detector.",{phase});
}

const exterior=columns(22,0x27ffee,0x100000,2072+13123);
export function acorn(p){
  if(!/^[01]{2}$/.test(p.word))throw Error("Choose two samples, for example 00 or 10.");
  const [u,v]=[...p.word].map(Number);
  const bits=0x2b283a60458en^(BigInt(u)<<14n)^(BigInt(v)<<24n);
  const seed=row([...exterior.slice(0,2072)].reverse().join("")+little(bits,46),-2072,exterior.slice(2072));
  const edit=p.word==="00"?[22,1]:undefined,changed=!!(edit&&p.flip);
  const sim=packedOrbit(seed,1584,-520,560,changes(p,edit));
  const hits=observe(sim,-1,"0111"),expected=[];
  for(let i=0;i<72;i++){
    const t=22*i,e=sim.cell(t,1)^Number(changed&&i===1),d=sim.cell(t+20,3);
    check(sim.cell(t+22,1)===((1-e)|d));
    if(!(e||d))expected.push(t+20);
  }
  check(hits.join()===expected.join());
  check(sim.cell(20,3)===u&&sim.cell(22,1)===u&&sim.cell(42,3)===(v^Number(changed)));
  const events=[
    point(sim,0,1,24,[0,13,23],"Start","The register starts high",
      "Site 1 is the memory. Sites 14 and 24 determine the first two samples. A high register blocks a report.","Register"),
    at(sim,20,3,1,"Sample","First sample is "+u,
      "Each sample comes from site 3. The next register equals NOT the current register OR this sample.","Data"),
    at(sim,22,1,1,"Memory","Rule 30 remembers "+u,
      changed?"Reverse this computed zero. The change also reaches the second data sample.":"The new register now controls the second opportunity.","Register")];
  events.push(point(sim,42,-1,5,[0,1,2,3],"Second",hits[0]===42?"Two lows produce 0111":"The second trial is quiet",
    "The rightmost extra cell carries sample "+sim.cell(42,3)+". A report requires a low register and a low sample together.","Window"));
  events.push(at(sim,44,1,1,"Reset",hits[0]===42?"The receiver rearms":"Keep the new register",
    "A report restores a one. The same update will be applied again in 22 ticks.","Register"));
  for(const t of hits.filter(t=>t>42)){
    events.push(at(sim,t,-1,4,"Later"+t,"A later coincidence",
      "The receiver is still running. The initial pair of bits controlled only the first two samples. Every later sample is generated by this orbit.","Receiver"));
  }
  events.push(at(sim,1584,1,1,"End","After 72 rounds",
    (hits.length?"Reports in this window occurred at "+hits.join(" and ")+". ":"No report occurred in these 72 rounds. ")+
    "The recurrence continues. This observation alone cannot certify permanent silence.","Register"));
  return lesson(sim,p,events,edit,"A stationary receiver with a one-bit memory",
    "Every report uses the same four physical cells. The register at site 1 is reread on the next round.",
    {hits,first:hits[0]??null,compareAt:42});
}

function movingWell(g,b,periods){
  // Prefix of the two intertwined, periodic command streams in Spring.
  const tracks=["I",g].map(k=>[
    ...glyphs[k].toString(2).padStart(30,"0")+(0x35de).toString(2).padStart(15,"0").repeat(3)
  ]);
  const column=BigInt("0b"+"1111110".repeat(40)),a=[column,column],c=[0n,0n];
  const len=710*periods+10;
  for(let j=0;j<len-75;j++)for(let k=0;k<2;k++){
    tracks[k].push(String(a[k]&1n));
    const high=BigInt(tracks[1-k][j])<<280n;
    [a[k],c[k]]=[((a[k]|high)>>1n)^(a[k]|c[k]),a[k]];
  }
  let east=(0x77c657c1n<<15n)|0x35den;
  for(let i=0;i<(b?28:56);i++)east=((east<<1n)|BigInt(i%7!==0))^(east|(east>>1n));
  return row(tracks[0].reverse().join("")+little(east,1),1-len);
}

export function well(p){
  if(!/^[01IX]\/[01]$/.test(p.word))throw Error("Use 0, I, X or 1 then a slash and the starting bit.");
  const g=p.word[0],b=Number(p.word[2]),table={"0":"00","I":"01","X":"10","1":"11"}[g];
  const edit=[588,-151],sim=packedOrbit(movingWell(g,b,9),4480,-1700,520,changes(p,edit));
  const events=[at(sim,0,3,1,"Input","Start with "+b,
    "Each period runs a keep instruction and then table "+g+". The generated bit will select a phase of a cyclic tag program.","State")];
  let v=b,probes="";
  for(let i=0;i<8;i++){
    const t=560*i,x=-150*i;
    check(sim.cell(t,x+3)===v&&sim.cell(t+28,x-1)===v);
    const changing=p.flip&&i===1;
    probes+=v;
    events.push(at(sim,t+28,x-1,1,"Visit"+i,"Visit "+(i+1)+" selects phase "+v,
      "The moving probe is "+(v?"high, corresponding to a marked one.":"low, corresponding to an unmarked one.")+
      (changing?" Flip the probe now to redirect the appendant.":" Its site moves 150 places west between visits."),"Probe"));
    const key=v^Number(changing);
    const command=point(sim,t+280,x-83,12,[0,6,11],"Lookup"+i,g+" maps "+key+" to "+table[key],
      "The first two highlighted sites are the lookup table. The third is the generated argument. Only the selected entry is applied.","Lookup");
    check(command.value===table+key);
    if(i<2)events.push(command);
    v=Number(table[key]);
  }
  check(sim.cell(4480,-1197)===v);
  events.push(at(sim,4480,-1197,1,"Continue","The generated state is "+v,
    "The eight probes read "+probes+". The proof covers every later visit. A fixed-site alarm for this reader remains open.","State"));
  return lesson(sim,p,events,edit,"Generated commands on a moving clock",
    "The animation counts Rule 30 ticks. Binary tag steps use a different, growing clock.",
    {probes,compareAt:1148});
}

function selectorSeed(w,a,b,c,d,more){
  const clock="03030303032112123",tail="00101111110010100101001110";
  const turn=(x,n,k)=>{
    const mask=(1n<<BigInt(n))-1n;
    for(let i=0;i<k;i++){
      const y=x|(BigInt(clock[i%17])<<BigInt(n));
      x=(y^(y>>1n|y>>2n))&mask;
    }
    return little(x,n);
  };
  let phase=0,line="";
  const block=(width,delta,z)=>{
    line=turn(z,width,phase)+line;
    phase=(phase+delta)%17;
  };
  for(const u of w){
    if(u==="0")for(let k=0;k<5;k++)block(102,15,0x1c6e75af1b9e2bc543884630e2n);
    else{
      for(let k=0;k<8;k++)block(54,3,0x1c6e75af1b9d6bn);
      block(78,0,0x1ca53f47294fd1ca53f4n);
    }
  }
  const i=a+2*b,index=1-d+2*((1-d)^c);
  const high=[0x38dceb593761n,0x394a7ef27ba9n,0x59568a7c0413n,0x594a1fe9b6f0n][i];
  const init=4n*high+BigInt([75,228,78,225][i]>>2*index&3);
  const header=tail.repeat(9),trigger=header.slice(0,89)+"1"+header.slice(90);
  let code="";
  for(let j=0;j<more.length;j+=2){
    const e=Number(more[j]),f=Number(more[j+1]);
    code=String(1-f)+String((1-f)^e)+code;
  }
  const front=turn(init,49,(34-435*w.length%34)%34);
  return row(code+front+line+trigger,-19-code.length,"0",tail);
}

export function selectNext(p){
  if(!/^[01]{1,12}\/[01]{2}\/[01]{2}(?:\/(?:[01]{2}){1,6})?$/.test(p.word))
    throw Error("Use 1–12 binary digits / two bits / two bits. Optionally append / and one to six pairs.");
  const [w,ab,cd,more=""]=p.word.split("/"),[a,b,c,d]=[...ab+cd].map(Number);
  const seed=selectorSeed(w,a,b,c,d,more),n=w.split("1").length-1;
  const t=68+435*w.length+17*n,k=more.length/2;
  const edit=k?[0,-21]:[t+43,t+26];
  const sim=packedOrbit(seed,t+44+k,-595,750+510*w.length,changes(p,edit));
  const events=[at(sim,0,119+510*w.length,1,"Pulse","Start one population pulse",
    "Each input digit occupies 510 cells. A zero takes 435 ticks to cross. A one adds 17 more."+
    (k&&p.flip?" Change site −21 to complement the first extra pair.":""),"Launch")];
  const choice=point(sim,t,t-19,49,[4,30,48],"Choice","Parity selects an entry",
    "A count of "+n+" selects entry "+n%2+" of "+ab+". The highlighted cells hold the computed index followed by both operands.","Select");
  check(choice.value===String(n%2)+ab&&events[0].raw==="1");
  events.push(choice);
  const first=Number(ab[n%2]),key=first^Number(!k&&p.flip);
  const middle=at(sim,t+43,t+24,3,"Result","The result becomes the next argument",
    "The first two cells encode "+cd+". The third carries "+first+" from the previous choice."+
    (p.flip&&!k?" Flip it to select the other entry.":" The next tick applies Rule 30 directly to these three cells."),"Operands");
  check(middle.raw===String(1-d)+String((1-d)^c)+first);
  events.push(middle);
  const next=at(sim,t+44,t+25,1,"Next","Second result is "+cd[key],
    "The new center cell is entry "+key+" of "+cd+". A lookup can keep, toggle, set or clear the previous result.","Output");
  check(next.raw===cd[key]);
  events.push(next);
  let states=next.raw,slots="";
  for(let i=0;i<k;i++){
    const r=-19-2*i,when=t+44+i;
    let slot=Number(states[i]);
    for(let u=0;u<when;u++)slot^=1^sim.cell(u,r+u)^Number(p.flip&&r===-21&&u===0);
    slots+=slot;
    const result=at(sim,when+1,r+when-1,1,"Extra"+i,"Extra pair "+(i+1)+" uses entry "+slot,
      "Exactly one of these two input fields affects the new bit. The chosen index depends on the previous result and the parity of earlier zeros along its moving ray. A separate prefix also affects the output.","Next");
    states+=result.raw;
    events.push(result);
  }
  return lesson(sim,p,events,edit,"A generated lookup feeds the next tick",
    "The displayed address and time follow the pulse. They are external reads.",
    {states,slots,first,compareAt:t+44+(k?1:0)});
}

function followCanal(sim,p,w,sel,edit,events){
  const plans={"01":[1,138],"1":[1,151],"11":[2,332],"10":[1,385]};
  const live=!!plans[w]&&!(p.flip&&edit),b=1360052;
  const [k,d]=live?plans[w]:!w?[0,11]:w==="01"?[2,425]:
    w==="1"&&sel===2?[1,257]:w==="10"&&sel===4?[1,205]:
    w==="10"&&sel!==3?[1,192]:[1,231];
  const t=33148+d,x=b-41*k;
  const cap=at(sim,33148,b+1,7,"Cap","A shared starting point",
    "All seven inputs and the nine diagnostic copies agree on these seven cells at tick 33,148. The continuation to the east determines what happens next.","Cap");
  check(cap.raw===little(74,7));
  events.push(cap);
  const station=at(sim,t,x+1,live?16:11,"Relay",live?"Start the relay":"A permanent lock",
    live?"This sixteen-cell packet can move through the western wall. Each station regenerates it 41 cells farther west.":
    "The eleven cells enter a closed set. No later eastern continuation can produce an alarm at the receiver.","Station");
  check(live?station.raw===little(0xadb,16):[0x45c,0x5c,0x35c].some(v=>station.raw===little(v,11)));
  events.push(station);
  const arrival=live?t+(33172-k)*129:null;
  for(let i=1;live&&i<=2;i++){
    const packet=at(sim,t+i*129,x+1-i*41,16,"Hop"+i,"The packet travels "+41*i+" cells",
      "This preview shows the launch. Lean carries the signal to sites 0 and 1. The first 01 there is at tick "+arrival.toLocaleString("en-US")+".","Relay");
    check(packet.raw===station.raw);
    events.push(packet);
  }
  return lesson(sim,p,events,edit,"From a real mark to a two-cell alarm",
    "The preview ends near the source. The receiver time follows from regeneration through the remaining stations.",
    {arrival,time:t,station:x,compareAt:t});
}

const mastWall=columns(14,0x377f,0,729);
export function mast(p){
  if(!/^[GR]\/[01]{2}(?:\/[123])?$/.test(p.word))
    throw Error("Use G or R / two bits. On G/01 and G/11 add /2 to edit the writer or /3 for the child.");
  const [tuning,w,d]=p.word.split("/"),retry=tuning==="R",[a,b]=[...w].map(Number);
  const spacer=a?(retry?0xc7b406029c7:0x17daa96029c7):0xe3bc06029c7;
  const seed=row(mastWall[0]+little(spacer,45)+direct(w,0).data.slice(42),-1,mastWall.slice(1));
  const writer=a?[2,71]:[6,72],child=[a?786:790,849];
  const [sel,edit]=choose(d,retry&&a?{1:[0,77]}:b?{2:writer,3:child}:{});
  const changed=!!(edit&&p.flip),hot=Number(!changed&&(b||retry&&a));
  const stored=(retry?[364,3724,448,630]:[364,3724,700,3920])[2*a+b];
  const lock=changed?([0,b?1078:364,a?588:322,a?4256:4298][sel]):stored;
  const end=retry&&a&&b&&!changed?826:lock+70;
  const sim=packedOrbit(seed,end,-520,1380,changes(p,edit));
  const pattern=little(0x546c4,19),hits=observe(sim,5,pattern);
  const expected=[];
  for(let t=lock;t<=end;t+=14){
    check(sim.cell(t,0)===hot);
    if(hot&&t+9<=end)expected.push(t+9);
  }
  check(hits.join()===expected.join());
  const events=[at(sim,0,77,1,"First",retry&&a?"The first letter already marks":"Delete the first letter",
    (retry?"In R the first and third launches can mark. ":"In G only a generated letter can mark. ")+
    (changed&&sel===1?"Flip the first head, keeping the spacer fixed.":"The spacer depends on the program and the first bit. All nineteen detector sites start the same."),"Head")];
  if(!changed||sel!==1){
    events.push(at(sim,...writer,1,"Writer",b?"Write one new symbol":"Write nothing",
      (a?"Zero on this tap means one. ":"This tap stores the head directly. ")+
      (changed&&sel===2?"Change this physical writer after reading it.":
        b?"The third launch will read a generated one.":"The queue now empties."),"Writer"));
    if(b&&(!changed||sel===3))events.push(at(sim,...child,1,"Child","The generated head is marked",
      (changed?"The ordinary run reaches the mark. Flip this physical head now.":
        retry&&a?"Memory already holds the first success. Repeated reports say nothing new about this second mark.":
        "The low tap encodes one. The receiver still has to store the result."),"Marked tap"));
  }
  events.push(at(sim,lock,0,1,"Stored","A permanent "+hot+" at the clock readings",
    "Read site 0 every fourteen ticks from this point. It will keep giving "+hot+" for any later continuation beyond the protected region.","Memory"));
  for(let i=0;i<Math.min(3,hits.length);i++){
    events.push(at(sim,hits[i],5,19,"Report"+i,i?"Read the same stored bit again":"The first alarm word",
      "All nineteen sites match. The same memory produces this word every fourteen ticks. Each report refers to the stored success.","Receiver"));
  }
  events.push(at(sim,end,0,1,"Later",hot?"The memory is still high":"No report at any time",
    hot?"The nineteen-cell check and the single cell at the clock readings agree on the stored value.":
    "The initial scan is silent. The lock proves the same for every later tick.","Memory"));
  return lesson(sim,p,events,edit,"A fixed receiver remembers a mark",
    "The detector checks every tick. Site 0 also exposes the stored value at multiples of fourteen.",
    {lock,hot,hits,first:hits[0]??null,compareAt:stored+9<=end?stored+9:lock});
}

export function productive(p){
  if(!/^(?:-|[01]{1,2})(?:\/[12])?$/.test(p.word))throw Error("Enter up to two bits or −. On 1, use 1/1 to select the writer.");
  const [w,d]=p.word.split("/"),q=w==="-"?"":w;
  const v=BigInt("0b"+[...direct(q,0).data].reverse().join(""))^(0x831n<<42n);
  const seed=row(little(v,79),0,plate);
  const [,edit]=choose(d,{"1":{1:[0,74],2:[610,676]},"01":{2:[6,69]},"11":{2:[4866,4932]}}[w]||{});
  const changed=p.flip&&edit;
  const sim=packedOrbit(seed,28644,-520,5500,changes(p,edit));
  const hits=observe(sim,2578,"1010001110011100");
  const arrival={"1":5394,"01":12251,"11":19825}[w];
  check(hits.join()===(arrival&&!changed?String(arrival):""));
  const events=[point(sim,0,42,33,[0,4,5,11,32],"Start","Switch four program cells",
    "Sites 42, 46, 47 and 53 change the first appendant from 1 to 10. The last highlighted cell, site 74, is the first tap. "+
    (changed&&edit[0]===0?"Change this one writer after reading it.":"The detector and input are unchanged by the program switch."),"Program")];
  if(w==="10"){
    events.push(at(sim,4866,4932,1,"Miss","The marked slot reads zero",
      "The tape has become 010. This high tap encodes the zero at the front. The second slot removes it.","Tap 4"));
    events.push(at(sim,4914,4974,1,"Return","A new 10 starts a new pass",
      "The original letters have gone. This low tap encodes a generated one. The first slot appends 10 again. The queue alternates between 10 and 010 forever.","Tap 7"));
    check(events[1].raw==="1"&&events[2].raw==="0");
  }else if(arrival){
    const when=w==="1"?610:w==="01"?6:4866;
    events.push(at(sim,when,w==="1"?676:w==="01"?69:4932,1,"Mark",
      changed&&edit[0]===0?"Inspect the old launch site":"A one reaches the marked slot",
      changed&&edit[0]===0?"The ordinary generated one no longer supplies a valid marked head.":
        (w==="1"?"The written 10 starts with one. ":"An original one survives to the second slot. ")+
        (changed?"Reverse this physical tap.":"Follow the signal to the fixed window."),"Tap 4"));
    events.push(at(sim,arrival,2578,16,"Report",changed?"No report":"A single report",
      changed?"The original detector date passes with no match.":"All sixteen bits match at the same sites used for the other program.","Detector"));
  }
  events.push(at(sim,28644,2578,16,"Closed","The window can never fire again",
    w==="10"?"The next marked trial is at tick 316,338. Although the queue keeps writing, every later trial misses and every later detector test is silent.":
    "The steering front has crossed the detector. The background excludes the word forever.","Window"));
  return lesson(sim,p,events,edit,"One fixed detector, two different programs",
    "The productive 10 loop keeps writing after the receiver has closed.",{hits,first:hits[0]??null,compareAt:arrival??28644});
}

export function restored(p){
  if(!/^1[01]\/[01]{2}$/.test(p.word))throw Error("Use 10 or 11 followed by /00, /10, /01 or /11 for the two changes.");
  const [w,mask]=p.word.split("/"),q=1357058,late=w==="10",b=1360052;
  const upper=direct(w,0).data.slice(42);
  const seed=row(little(runwayWest,66296)+upper,q-66296);
  const trials=late?[[818,q+836],[7090,q+7098]]:[[770,q+794],[7058,q+7063]];
  const flips=new Map(trials.filter((_,i)=>mask[i]==="1"));
  const ix=parseInt(mask,2);
  const [k,d]=(late?[[1,385],[1,205],[1,231],[2,267]]:
    [[2,332],[3,775],[1,231],[1,138]])[ix];
  const active=ix===0||ix===3,station=b-41*k,date=33148+d;
  const sim=packedOrbit(seed,date,q-650,q+7690,flips);
  const events=[at(sim,0,q+32,1,"Start",ix?"A diagnostic copy of "+w:"Ordinary run on "+w,
    "The first switch changes the earlier read, the second changes the later one. Both are initially off in "+w+"/00. The two copies start from exactly the same patch.","Input")];
  events.push(at(sim,...trials[0],1,"Earlier",late?"The generated parent":"The first marked launch",
    (late?"The ordinary parent tap reads a physical zero, encoding a one. ":"This is the first marked head on the ordinary 11 run. ")+
    (ix&2?"Change the cell now.":"Leave this cell alone."),"Earlier tap"));
  events.push(at(sim,...trials[1],1,"Later",late?"Inspect the child tap":"Inspect the second marked visit",
    (ix&2?"The first edit has already changed the bit here. ":
      late?"The ordinary child supplies the first mark. ":"Continuing the raw command sequence produces another marked visit. ")+
    (ix&1?"Flip this cell now.":"Keep this cell as it is."),"Later tap"));
  const result=at(sim,date,station+1,active?16:11,"Receiver",
    ix===3?"A packet returns":active?"The ordinary packet":"One change causes permanent silence",
    ix===3?(late?"The packet returns even though the final head still has no valid marked parse. ":
      "Each individual edit blocks the signal. Both together restore it. ")+"The first 01 is now at tick 4,312,345.":
    active?"The ordinary run sends a packet and reaches the alarm at tick "+(late?"4,312,592.":"4,312,410."):
    "This lock keeps the fixed detector silent. Try both changes together with /11.","Station");
  if(active)check(result.raw===little(0xadb,16));
  events.push(result);
  return lesson(sim,p,events,null,"One or two interventions on the same patch",
    "The animated region ends at the station. The relay proof determines the first report at sites 0 and 1.",
    {arrival:active?date+129*(33172-k):null,station,date});
}
