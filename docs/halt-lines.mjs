// Source steps only label events. The receiver scans the actual orbit.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {stopWall} from "./controller-data.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps,scan} from "./halt.mjs";
import {advance,phase,west,undo} from "./halt-lab.mjs";

export function columns(bits,a,b,count){
  let s="";
  for(let i=0;i<count;i++){
    s+=a&1;
    [a,b]=[(a>>>1|((a&1)<<(bits-1)))^(a|b),a];
  }
  return s;
}
const roof=w=>little(advance(55<<10,1+4*age(w)),16);
const blank=w=>w==="-"?"":w;
const span=(sim,t,i,n,id,label,info,role)=>point(sim,t,i,n,taps(n),id,label,info,role);

export function canal(p){
  if(!/^(?:[0-9]|1[0-9]|20)\/[01-]$/.test(p.word))
    throw Error("Use 0 to 20 relays, then / and 1, 0 or − for empty.");
  const [level,v]=p.word.split("/"),w=blank(v),n=Number(level),b=41*n;
  const seed=row(little(0x2f7200151329cn,51)+roof(w),b+1,columns(13,0x13d6,0x1290,533));
  const edit=w==="1"?[196,b+248]:undefined;
  const sim=packedOrbit(seed,1150+129*n,-540,b+794,changes(p,edit));
  const first=scan(sim,0,"01"),events=[span(sim,0,b+52,6,"Start","Send from site "+b,
    "Each relay is 41 cells away from the next one. The input selects the moving register.","Register")];
  if(edit){
    events.push(span(sim,196,b+248,1,"Write","A new one at the head",
      "The first command writes the one that marks the second command. Here a low cell encodes that one."+
      (p.flip?" The diagnostic raises just this cell after sampling.":""),"Tap 4"));
    events.push(span(sim,1131,b+4,1,"Pin","Eleven ticks before launch",
      "A zero in this position allows the ordinary packet to launch. Changing the earlier write raises this bit.","Pin"));
  }
  const arrivals=[];
  if(first!==null){
    for(let i=0;i<=n;i++){
      const site=b-41*i,t=scan(sim,site,"01");
      check(t===1142+129*i&&sim.read(t,site+1,16)===little(0xadb,16));
      arrivals.push(t);
      events.push(span(sim,t,site,2,i===n?"Alarm":"Relay",i===n?"First report at the origin":"Packet at site "+site,
        "The pair reads 01. The same 16-cell packet appears at each station, 129 ticks apart.","Pair"));
    }
  }else{
    const lock=w==="1"?1144:w?273:260;
    events.push(span(sim,lock,b+1,11,"Lock","The sender stops",
      "These eleven cells enter a set proved to prevent a packet forever. The same test works at every distance.","Shield"));
    events.push(span(sim,1145+129*n,0,2,"Quiet","Silent at every distance",
      "A later match is excluded by the locked state. Changing the distance adds no false reports.","Sites 0–1"));
  }
  return lesson(sim,p,events,edit,"Follow the same packet",
    "Distance changes the travel time. The marked input still reaches its first mark on command one.",
    {first,arrivals});
}

export function rearm(p){
  if(!/^[01-]$/.test(p.word))throw Error("Enter 1, 0 or − for empty.");
  const w=blank(p.word),edit=w==="1"?[196,212]:undefined;
  const base=[...columns(20,0xefeee,0,1524)].reverse().join("");
  const seed=row(base+little(164,9)+little(43,6)+roof(w),1-base.length,stopWall);
  const sim=packedOrbit(seed,1600,-540,780,changes(p,edit));
  const events=[span(sim,0,1,9,"Start","Ready for a sample",
    "The nine-cell entrance returns every 20 ticks. The receiver stays active indefinitely.","Entrance")];
  if(edit)events.push(span(sim,196,212,1,"Write","The second command is marked",
    "This is the new one. Flipping its low tap suppresses the ordinary report, but the active receiver can fire later.","Tap 4"));
  events.push(span(sim,960,1,9,"Ready","The same entrance returns",
    "Forty-eight rounds have passed. The next sample is sixteen ticks away.","Entrance"));
  if(edit&&p.flip)events.push(span(sim,976,0,11,"Check","A missing report",
    "The original input matches at tick 976. After the edit these eleven bits do not match. The receiver remains active.","Detector"));
  const hits=[];
  for(let t=0;t<=1600;t++){
    if(sim.read(t,0,11)!=="00101010111")continue;
    hits.push(t);
    const falseAlarm=w==="0";
    events.push(span(sim,t,0,11,falseAlarm?"False":hits.length===1?"Report":"Again",
      falseAlarm?"A false alarm on tape 0":p.flip?"A later report":hits.length===1?"The receiver fires":"The receiver fires again",
      falseAlarm?"The only symbol was zero. The source drained without a mark, yet the physical pattern still appeared.":
      "Site 9 is high during the sampling phase. The whole pattern is present at sites 0 through 10.","Detector"));
    events.push(span(sim,t+4,1,9,"Reset","Ready again",
      "Compare the nine bits with tick zero. The clock has reset the receiver even after a report.","Entrance"));
  }
  if(!hits.length)events.push(span(sim,1600,1,9,"End","Eighty rounds checked",
    "No report in the replay window. This observation alone cannot establish permanent silence.","Entrance"));
  const result=lesson(sim,p,events,edit,"Why a clock is insufficient",
    "The receiver resets every time. The zero input exposes the missing check for a genuine command.",
    {first:hits[0]??null,hits});
  if(edit)result.comparison=976;
  return result;
}

export function queueNor(p){
  const w=blank(p.word);
  if(p.word!=="-"&&!/^(?:[01]{1,8}|100[01](?:1010){1,6}1)$/.test(w))
    throw Error("Enter up to eight bits, − for empty, or a longer example such as 100110101.");
  const t=w.length<9?0:w.length-1,v=t?w.at(-1)+w[3]:w,a=9+104*t;
  const upper=advance(0x5668,2*(age(v)%32));
  let data=Array.from({length:104*t},(_,i)=>phase(47+i-104*t)).join("")+little(0x16c78,18)+little(upper,15);
  for(let i=0;i<t;i++)data=undo(data.slice(1),1);
  const edit=v.length>=2&&v[0]==="1"?[t+2,a+20]:undefined;
  const end=128+209*t;
  const sim=packedOrbit(row(data+"0",9,west),end,-542,a+568,changes(p,edit));
  const first=scan(sim,-2,"0011");
  const events=[span(sim,0,9,4,"Start",t?"Prepare "+t+" earlier commands":"A direct queue input",
    t?"The prefix uses the length, final bit and fourth bit of the input. It leads to the moving register after "+t+" ticks.":
    "The direct board depends on the first two symbols. It can miss a mark. Try 01.","Entrance")];
  if(t)events.push(span(sim,t,a,9,"Ready","End of the prepared prefix",
    "The register now carries "+v+". A one has advanced from an earlier write. The four-cell detector is already active.","Receiver"));
  if(edit){
    events.push(span(sim,t+2,a+20,1,"Move","The promoted head",
      "This cell holds the complement of the new head bit "+v[1]+". A separate one-cell edit exchanges the two outcomes.","Head tap"));
  }
  const contacts=[];
  for(let i=0;i<=8;i++){
    const u=t+10+i*11,pair=sim.read(u,a+8,2);
    contacts.push(pair);
    const accepts=pair==="00";
    events.push(span(sim,u,a+8,2,accepts?"Send":"NOR",accepts?"Both inputs are low":"Wait "+(i+1)+" rejected",
      accepts?"The NOR gate opens. The signal can now propagate to the four fixed sites.":
      pair==="01"?"One low input is insufficient. The entrance will be ready again in one tick.":
      "Both inputs are high. The entrance resets before the next test.","Inputs"));
  }
  const miss=!t&&w.startsWith("01");
  check(first===(contacts.includes("00")?end:null));
  events.push(span(sim,end,-2,4,first?"Alarm":miss?"Miss":"Quiet",first?"First 0011 at the origin":
    miss?"A real mark was missed":"The receiver stays closed",first?
    "The detector checked sites −2 through 1 on every tick. The earlier rejected inputs made no report.":
    miss?"The first command consumes zero. The next command sees one at its marked phase, but the detector stays silent forever.":
    "The closed entrance prevents every later report. This receiver only detects a particular promotion.", "Sites −2 to 1"));
  return lesson(sim,p,events,edit,"Two low inputs release the signal",
    "The direct board never reports without a mark. It can still fail to report one. The longer examples have an extra preparation step.",
    {first,contacts,miss});
}

function ribbon(q,w){
  const n0=3*Math.floor(w.length/3);
  let bits="";
  for(let i=0;i<n0;i+=3){
    const b=w[i+2];
    bits+=w.slice(i,i+3)+(b+"0"+b).repeat(q);
  }
  bits+=w.slice(n0);
  const inputs=[];
  let side="";
  for(let i=0;i<bits.length;i++){
    if(i%3===1)inputs.push(bits[i]+"1");
    else if(bits[i]==="1")side+=i%3===0?"1":"0";
  }
  if(bits.length%3===1)side="1"+side+"0";
  if(bits.length%3===2&&side)side=side[0]==="1"?side.slice(1)+"0":"1"+side.slice(1);
  if(side.length%2)side+="1";
  for(let i=0;i<side.length;i+=2)inputs.push(side[i+1]+side[i]);
  const n=bits.length+2,cap=123+286*n,end=1443+1606*n;
  const stripe=Array.from({length:cap-9},(_,i)=>phase(47+i));
  for(let i=0;i<inputs.length;i++){
    stripe[143*i+12]=inputs[i][0];
    stripe[143*i+13]=inputs[i][1];
  }
  const head=stripe.join("")+little(176,8)+bits;
  return row(head+"0".repeat(end-9-head.length)+"1",9,west);
}

export function growth(p){
  if(!/^[0-4]\/(?:[01]{1,15}|-)$/.test(p.word))
    throw Error("Use a rate from 0 to 4, then / and at most 15 bits, or − for empty.");
  const q=Number(p.word[0]),w=blank(p.word.slice(2)),n=Math.floor(w.length/3);
  const stamps=k=>286*(k+Math.min(n,k)*q)+11;
  const limit=w.length+2*n*q+1,end=stamps(limit)+29;
  const sim=packedOrbit(ribbon(q,w),end,-540,560);
  const first=scan(sim,-2,"0011"),sign=scan(sim,13,"11101");
  const events=[span(sim,0,13,5,"Start","Watch two fixed words",
    "Read 11101 here, and 0011 at sites −2 through 1. Both patterns are checked at every tick.","Head window")];
  let tape=w,mark=null;
  const visits=[],table=["1","1","01"+"101".repeat(q)];
  for(let j=0;tape&&j<=3*limit+1;j++){
    if(j%3===1){
      const t=stamps((j-1)/3);
      check(sim.read(t,13,5)==="1110"+tape[0]);
      visits.push([j,t,tape.length]);
      const marked=tape[0]==="1";
      events.push(span(sim,t,13,5,marked?"Mark":"Read","Step "+j+" · "+tape.length+" queued",
        "The source queue begins "+tape.slice(0,16)+(tape.length>16?"…":"")+
        ". Site 17 carries the current head. "+(marked?"The five-cell alarm fires now.":"Zero keeps this opening quiet."),"Sites 13–17"));
      if(marked){mark=j;break;}
    }
    tape=tape.slice(1)+(tape[0]==="1"?table[j%3]:"");
  }
  check(sign===(mark===null?null:stamps((mark-1)/3))&&first===(sign===null?null:sign+29));
  events.push(span(sim,first??end,-2,4,first?"Alarm":"Quiet",first?"A second report 29 ticks later":"Both alarms stay silent",
    first?"The lower detector receives the report after a fixed delay. Either detector is sufficient.":
    !tape?"The source tape has drained. The detectors never report.":
    "The displayed queue is still running. The proof excludes every future hit, including on tapes that grow indefinitely.","Sites −2 to 1"));
  return lesson(sim,p,events,undefined,"Compare the head with both detectors",
    "Queue lengths come from a separate tag interpreter. All highlighted bits come from the Rule 30 orbit.",{first,sign,mark,visits});
}

// Read the stationary pair on every tick, including between source commands.
export function glimpse(p){
  if(!/^(?:17|12)\/(?:[0-9]|1[0-9]|20)\/(?:[01]{1,20}|-)$/.test(p.word))
    throw Error("Use 17 or 12, /, visit 0 to 20, /, and 1 to 20 bits or −.");
  const [x,v,raw]=p.word.split("/"),w=blank(raw),k=Number(v);
  const t0=11+286*k,edit=[t0+(x==="12"?11:0),Number(x)];
  const end=p.flip?t0+25:286*Math.max(k,w.length+2)+40;
  const sim=packedOrbit(ribbon(0,w),end,-540,560,changes(p,edit));
  const first=scan(sim,7,"01");
  if(first!==null&&first<t0)throw Error("The board reports sooner. Choose visit "+Math.floor(first/286)+" or earlier.");
  const events=[span(sim,0,7,2,"Start","Watch two adjacent sites",
    "The fixed detector watches 7 and 8 on every tick. At phase one it sees zero beside the current head. The selected diagnostic changes site "+x+" after sampling.", "Detector")];
  let tape=w,mark=null;
  const visits=[];
  const pop=word=>{tape=tape.slice(1)+(tape.startsWith("1")?word:"");};
  for(let i=0;11+286*i+15<=end;i++){
    const t=11+286*i,tick=t+15;
    pop("1");
    const head=tape[0]||"0",detail=tape?"Tape "+tape.slice(0,12)+(tape.length>12?"…":"")+". ":"The queue has drained. ";
    const altered=!!p.flip&&i===k;
    visits.push(head);
    check(sim.read(t,17,1)===head);
    if(head==="1")mark=3*i+1;
    const mid=sim.read(t+11,12,1),pair=sim.read(tick,7,2);
    check(mid===String((1-Number(head))^Number(altered&&x==="17")));
    check(pair==="0"+(Number(head)^Number(altered)));
    if(i<=k||head==="1"){
      events.push(span(sim,t,17,1,"Head","Visit "+i+" · site 17",
        detail+"The first tap carries "+head+"."+(altered&&x==="17"?" The diagnostic now reverses this bit.":""),"Head bit"));
      events.push(span(sim,t+11,12,1,"Invert","Eleven ticks later",
        "Site 12 is the complement of the transmitted bit."+(altered&&x==="12"?" The diagnostic now reverses this bit.":""),"Complement"));
      events.push(span(sim,tick,7,2,pair==="01"?"Alarm":"Miss",pair==="01"?"First 01 at sites 7 and 8":"No report on this visit",
        "The pair now reads "+pair+". "+(altered?"The edit exchanged the outcomes at this visit.":"Site 8 shows the head at command "+(3*i+1)+"."),"Detector"));
    }
    if(pair==="01"||altered)break;
    pop("1");pop("01");
  }
  check(first===(events.at(-1).id==="Alarm"?events.at(-1).tick:null));
  if(first===null)events.push(span(sim,end,7,2,"Quiet",p.flip?"The comparison window closes":"Silent for every tick",
    p.flip?"The edit prevents this hit. This short diagnostic makes no claim about later visits.":
    "The proof rules out every future 01 on this ordinary run.","Detector"));
  const result=lesson(sim,p,events,edit,"A head reaches the alarm in fifteen ticks",
    "The labels follow a separate cyclic tag interpreter. The three readings come directly from Rule 30. The input was arranged for this one program.",
    {first,visits,mark});
  result.comparison=t0+15;
  return result;
}
