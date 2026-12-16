// Every reading here comes from a single packed Rule 30 orbit.
// The inferred transitions only check its output. They never drive it.
import {records,contact,coupler,broadcast,duo} from "./send-data.mjs";
import {unpack} from "./holly.mjs";
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const expand=([n,b])=>unpack(b,n);
const all=n=>Array.from({length:n},(_,i)=>i);
const index=word=>parseInt([...word].reverse().join(""),2);
const edits=edit=>edit?new Map([edit]):undefined;
const read=(sim,events)=>(...args)=>{
  const e=point(sim,...args);
  check(!events.length?e.tick===0:e.tick>events.at(-1).tick);
  events.push(e);
  return e.value;
};
function result(sim,p,events,send,span=90){
  send.trace=sim.trace?.join("");
  return finish(sim,{...p,flip:false},events,{span,siteAxis:true,canFlip:false,send,
    comparison:send.edit?`Diagnostic · Site ${send.edit[1]} changes just after the reading at tick ${send.edit[0]}.${send.caution?" "+send.caution:""}`:send.caption});
}

export function bankRun(p){
  const gate=p.mode==="nandpair",op=gate?"gate":"shift";
  if(!/^[01]{4}$/.test(p.word))throw Error("Enter four bits, front first. Try 0011.");
  const west=expand(records.controls[op]),period=records.period[op],rounds=gate?4:8;
  const stamp=records.pins.reduce((v,x,i)=>v|(+p.word[i]<<(x-1954)),records.base);
  const bits=[...stamp.toString(2).padStart(26,"0")].reverse().join("");
  const seed=row(west+bits,1954-west.length,"0","110010");
  const sim=packedOrbit(seed,records.delay+rounds*period+663,-800,2270);
  const events=[],put=read(sim,events),turns=[];
  const input=put(0,1954,8,records.pins.map(x=>x-1954),"In","Four independent pins",
    "Change a bit to toggle just one initial site. The rest of the initial row stays identical.","abcd");
  check(input===p.word);
  let expected=p.word;
  for(let k=0;k<=rounds;k++){
    const tick=records.delay+period*k,code=records.inputs[index(expected)];
    put(tick,0,code.length,all(4),"P"+k,k?"Return "+k:"Initial packet",
      "A single packet at site 0 encodes four bits. The fixed read sites expose them 663 ticks later.","First 4");
    check(events.at(-1).raw===code);
    const taps=put(tick+663,-532,172,records.taps.map(j=>j+532),"R"+k,"Read "+k,
      "Read a, b, c, d at −518, −458, −361, −365. The fifth bit at −532 is the complement of a.","abcd · ¬a");
    events.at(-1).focus=-446;
    const bits=taps.slice(0,4),[a,b,c,d]=[...bits].map(Number);
    check(bits===expected&&+taps[4]===1-a);
    turns.push({tick:tick+663,bits,extra:taps[4]});
    expected=bits.slice(1)+(gate?a^(1-(c&d)):1-a);
  }
  return result(sim,p,events,{turns,gate,period,
    caption:"Green marks five direct readings at fixed sites. The four-bit memory returns to the same place each turn."},210);
}

export function linkRun(p){
  const changes={"1/X":"copy0","1/Y":"copy1","1/Z":"copy2","1/W":"copy3","1/A":"arrival","1/P":"pin"};
  if(!["1","0",...Object.keys(changes)].includes(p.word))throw Error("Try 0, 1 or a diagnostic copy such as 1/X.");
  const a=Number(p.word[0]),edit=contact.edits[changes[p.word]],west=expand(contact.west);
  const seed=row(west+contact.inputs[a],-9-west.length);
  const sim=packedOrbit(seed,22012,-1100,3150,edits(edit),contact.sensor);
  const events=[],put=read(sim,events),flag="0110";
  check(put(0,45,1,[0],"Bit","Initial bit","Only site 45 changes between ordinary inputs.")===p.word[0]);
  for(const [t,id,label,taps] of [[170,"W","Generated word",contact.taps.slice(1,5)],
      [182,"R","Read it back",contact.taps.slice(1,5)],[2878,"C","Daughter word",contact.taps.slice(5)]]){
    const word=put(t,t+13,41,taps,id,label,
      "A moving reader tracks four packet cells. The physical receiver needs no address from that reader.","Word");
    if(a)check(word===flag);
  }
  put(10055,8,3,all(3),"G1","First contact","The middle bit selects the left input if high, the right input otherwise.","Mux");
  check(index(put(10062,0,8,all(8),"1","First gate","The first pass returns the receiver to its starting state.","Gate"))===176);
  const arrival=put(20130,8,5,all(5),"In","Arrival","Five cells at the entrance to the second contact.","Port");
  const copy=put(20134,9,4,all(4),"G2","Literal port","Four adjacent cells are now visible at sites 9 through 12.","Word");
  const gate=index(put(20141,0,8,all(8),"2","Second gate","Gate 255 releases the signal. Gate 95 takes the quiet path.","Gate"));
  const fire=gate===255;
  check(fire===(!!a&&!edit)&&gate===(fire?255:95));
  if(fire)check(arrival==="11001"&&copy===flag);
  const line=put(21479,-890,19,all(19),"Row","Horizontal test","Compare all 19 sites with the fixed word. The vertical alternative starts at this tick.","Row");
  check((line===contact.spatial)===fire);
  const trace=sim.trace.join(""),start=trace.indexOf(contact.vertical);
  check(start===(fire?21479:-1)&&trace.indexOf(contact.vertical,start+1)===-1);
  put(21491,contact.sensor,1,[0],"Col","Thirteenth sample","The alarm needs just 13 consecutive bits at site −878.","Sensor");
  put(22012,contact.sensor,1,[0],"End","End of preview","The proof covers all later ticks too.","Sensor");
  return result(sim,p,events,{sensor:contact.sensor,start,edit,word:contact.vertical,
    caption:"The Queue reader follows the copies. A separate alarm watches site −878 continuously.",
    caution:"An edited queue may no longer represent a legal program."});
}

// The two ports have the same receiving phase and the same alarm.
export function portRun(p){
  const drain=p.mode==="drain",mode=p.word.split("/")[0];
  const allowed=drain?["010","011","010/W","010/P","010/R","010/E"]:["1","0","EARLY","1/X"];
  if(!allowed.includes(p.word))throw Error("Choose "+allowed.join(", ")+".");
  const edit=({"010/W":[3,34],"010/P":[21,49],"010/R":[33,61],"010/E":[57,83],"1/X":[98,120]})[p.word];
  const patch=drain?[...(mode==="010"?0x4412478:0x4512478).toString(2).padStart(27,"0")].reverse().join(""):coupler.seeds[mode];
  const seed=row(patch,9,coupler.left),end=drain?2350:2141;
  const sim=packedOrbit(seed,end,-250,440,edits(edit),2);
  const events=[],put=read(sim,events),attempts=[];
  let caught=null,spatial=null;
  for(let t=0;t<=end;t++){
    if(spatial===null&&sim.read(t,-2,4)==="0011")spatial=t;
    if(caught!==null)continue;
    const phase=sim.cell(t,3)===0&&sim.cell(t,6)===0;
    const low=sim.cell(t,19)===0,open=sim.cell(t,18)===0;
    const hit=phase&&low&&open;
    if(hit)caught=t;
    if(drain?t>0&&t<=273&&sim.read(t-1,17,6)==="111101":phase&&low)attempts.push(t);
  }
  const start=sim.trace.join("").indexOf("00");
  check(start===(caught===null?-1:caught+29)&&spatial===(caught===null?null:caught+31));
  if(drain){
    check(put(0,29,4,[3,2,0],"In","Initial queue","Site 29 selects the last bit. Both inputs use the same two appendants, 10 and 0.","Bits")===mode);
    for(const [t,x,id,label] of [[3,34,"W","Writer"],[21,49,"P","Pending bit"],[33,61,"R","Readback"],[57,83,"E","Empty test"]]){
      put(t,x,1,[0],id,label,mode==="011"?"A comparison at the same cell and time. The live queue has a different schedule after tick 21.":
        edit&&t>edit[0]?"This is the original probe location after an edit.":"A moving guide identifies this cell on the 010 trajectory. Only the fixed clock is used for detection.","Probe");
    }
    if(!edit)check(attempts.join()===(mode==="010"?"227,273":"")&&caught===(mode==="010"?273:null));
  }else{
    put(0,31,1,[0],"In","Load","The 0 and 1 patches differ at site 31. EARLY uses a separate patch.");
  }
  const contacts=new Set(attempts);
  if(caught!==null)contacts.add(caught);
  if(!drain&&mode!=="EARLY")contacts.add(98);
  for(const t of [...contacts].sort((a,b)=>a-b)){
    if(!drain&&t===98){
      put(98,120,1,[0],"R","Next head","The second moving probe copies the input. In the diagnostic run the cell is changed after this sample.");
      continue;
    }
    if(drain&&attempts.includes(t)){
      check(put(t-1,17,6,all(6),"Pkt","Packet arrives","The six-bit packet clears its four middle sites on the next tick.","Packet")==="111101");
      check(sim.read(t,18,4)==="0000");
    }
    put(t,3,17,[0,3,15,16],t===caught?"Hit":"Miss",t===caught?"Receiver accepts":"Receiver misses",
      "First pair at 3 and 6 gives the phase. Second pair at 18 and 19 gives gate and data. Only four lows together count.","Catch");
  }
  if(caught!==null){
    put(start,2,1,[0],"0","Clock low","Is the next tick also low?","Clock");
    put(start+1,2,1,[0],"00","Missing beat","This is the first adjacent pair of lows at site 2.","Clock");
    if(spatial!==end)put(spatial,-2,4,all(4),"Row","Row alarm","The first 0011 at sites −2 through 1.","Pattern");
  }
  put(end,-2,5,[0,1,2,3,4],"End","End of preview","Each observation came from this same evolving row.","Cells");
  return result(sim,p,events,{sensor:2,word:"00",start,edit,caught,spatial,attempts,
    caption:"The clock scans site 2 continuously. Only the explanatory labels use the moving probe dates."});
}

export function retryRun(p){
  const [input,gate,fault]=p.word.split("/");
  if(!/^[DEX]\/(101|110|100|111)$/.test(p.word)&&p.word!=="E/101/X")
    throw Error("Use D, E or X and /101, /110, /100 or /111. Try E/101/X to erase one packet.");
  const west=expand(broadcast.west[gate]),seed=row(west+broadcast.inputs[input],-west.length);
  const {stride,sensor,site}=broadcast,spatial=expand(broadcast.spatial),word=expand(broadcast.vertical);
  const end=2*stride+952+word.length-1,edit=fault?[0,5]:null;
  const sim=packedOrbit(seed,end,-5200,450,edits(edit),sensor);
  const trace=sim.trace.join(""),events=[],put=read(sim,events),slots=[];
  let next=trace.indexOf(word);
  for(let k=0;k<3;k++){
    const tick=k*stride,t=tick+952;
    const packet=put(tick,4,4,all(4),"S"+k,"Send "+k,
      "Every five commands the same four sites signal 0110 if the queue is empty.","Sender");
    const empty=packet==="0110";
    check(empty===(input==="E"||input==="D"&&k>0));
    const bit=put(t,sensor,1,[0],"G"+k,"Receiver "+k,"A low means the receiver is listening. Check the whole spatial pattern at the same tick.","Gate");
    const open=bit==="0",hit=sim.read(t,site,spatial.length)===spatial;
    check(open===(gate[k]==="1")&&hit===(empty&&open&&!(fault&&k===0)));
    check(hit===(next===t));
    if(hit)next=trace.indexOf(word,next+1);
    const again=put(t+8,sensor,1,[0],"A"+k,"Second reading","A high confirms that this contact is open.","Check");
    check((again==="1")===open);
    const beat=put(t+486,sensor,1,[0],"B"+k,"Heartbeat","Only an open contact expects a high here. A missed high indicates receipt.","Beat");
    check((beat==="1")===(open&&!hit));
    const done=t+word.length-1;
    put(done,sensor,1,[0],"V"+k,"Full word","The 4,096-bit vertical test is now complete for this slot.","Column");
    slots.push({tick,t,done,packet,open,hit,beat});
  }
  check(next===-1);
  return result(sim,p,events,{sensor,edit,slots,word,gate,input,start:trace.indexOf(word),
    caption:"The receiver listens on the 1s of its repeating schedule. The fixed pattern detector runs even while the receiver is closed."});
}

// The moving taps explain where the written values went. The alarm below
// tests one constant row window, with no tap address or time input.
export function dyadRun(p){
  if(!/^(?:[01]{2}|0[01]\/A|[01]0\/B)$/.test(p.word))
    throw Error("Use two bits. Append /A or /B to cut a regenerated 1 from an initial 0.");
  const [input,cut]=p.word.split("/"),[a,b]=[...input].map(Number),taps=duo.taps[input];
  const edit=cut==="A"?[266,352+b]:cut==="B"?[1330+68*a,1412+69*a]:null;
  const seed=row(duo.inputs[input],0,duo.left),end=28050-1020*a-4080*b;
  const sim=packedOrbit(seed,end,-290,end+400,edits(edit),duo.site,true);
  const mask=(1<<duo.word.length)-1,word=index(duo.word),hits=[];
  for(let t=0;t<=end;t++)if((sim.traceWords[t]&mask)===word)hits.push(t);
  check(hits.filter(t=>t<1330).length===Number(!a&&cut!=="A")&&
    hits.filter(t=>t>=1330).length===Number(!b&&cut!=="B"));
  const events=[],put=read(sim,events),dates=[0,266+68*a,1330+68*a+272*b,null,end];
  const expected=[input,""+b+(1-a),""+(1-a)+(1-b),null,input];
  const readings=[];
  for(const t of [0,dates[1],dates[2],...hits,end].sort((a,b)=>a-b)){
    if(hits.includes(t)){
      const bits=put(t,duo.site,duo.word.length,all(duo.word.length),t<1330?"A":"B",
        "Fixed detector","One continuous search at sites 749 through 763 found this word.","Match");
      check(bits===duo.word);
      continue;
    }
    const k=dates.indexOf(t),j=taps[k+1],span=taps[k]-j;
    const valid=!edit||t<=edit[0];
    const bits=put(t,t+j,span+1,[span,0],2*k+"",!k?"Input":valid?"After "+2*k+" commands":"Compare taps",
      valid?"At each pair of commands the front record moves back and is complemented.":"These are the original coordinates. The edited trajectory need not follow the same queue.","Records");
    if(valid)check(bits===expected[k]);
    readings.push({t,bits,valid});
  }
  return result(sim,p,events,{hits,edit,readings,sensor:duo.site,pattern:duo.word,
    caption:"All four inputs run forever. The detector reports regenerated ones. It does not signal a halt."});
}
