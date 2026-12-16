import {parityOrbit,registerSite} from "./parity-orbit.mjs";
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {bobbin,example,receiver} from "./bobbin-machine.mjs";
import {latchTable,trackTable,record} from "./track-engine.mjs";

// The source can be inspected independently. No detector calls this routine.
// Slot i is permanent, so even a long trace needs just one copy of its writes.
export function queueTrace(input,rules,phase=0,max=4096){
  const stream=[...input],tails=[input.length],m=rules.length;
  for(let k=0;k<max&&k<stream.length;k++){
    if(stream[k]==="1")stream.push(...rules[(phase+k)%m]);
    tails.push(stream.length);
  }
  const end=tails.length-1;
  return {input,rules,end,halted:end===stream.length,at(k){
    const tail=tails[k],p=(phase+k)%m,head=k<tail?stream[k]:"";
    const slice=(from=0,n=tail-k)=>stream.slice(k+from,Math.min(k+from+n,tail)).join("");
    return {k,phase:p,length:tail-k,head,append:head==="1"?rules[p]:"",slice};
  }};
}
const mod=(i,m)=>(i%m+m)%m;
const strip=(pattern,m,x,n,dir=1)=>Array.from({length:n},(_,i)=>
  String(Number(pattern>>BigInt(mod(x+dir*i,m))&1n))).join("");
const event=(tick,site,width,title,k)=>({tick,site,width,title,k});
const clocks={detector:2,condition:"Two consecutive zeros at site 2",lag:1};
// Eleven possible quiet rows at sites -4..2, in increasing site order.
// Membership only, with no knowledge of the phase or prior samples.
export const quietRows=["1110110","1000101","0101101","1101001","0001111","0011000",
  "0110101","0100101","1111101","1000001","0100011"];
function flagProgram(word,late,start){
  if(!/^[01]{1,6}$/.test(word))throw RangeError("Use one to six input bits.");
  const n=word.length,padded="0".repeat(2*n)+word;
  const bits=(x,length,step)=>strip(0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7n,143,x,length,step);
  const data=[...bits(635,858*padded.length+2)];
  [...padded].forEach((b,i)=>data[858*(i+1)]=String(1-Number(b)));
  const seed=row(data.join(""),597,bits(62,143,-1),bits(65,143));
  const latest=1194+1716*padded.length,limit=latest+512;
  const listen=late?Math.max(0,Math.min(limit,Number.isSafeInteger(start)?start:latest+64)):0;
  const sim=packedOrbit(seed,late?limit+1716*n+512:latest+11,-600,seed.start+data.length+1000,undefined,2);
  const first=sim.trace.findIndex((v,i)=>i>0&&!v&&!sim.trace[i-1]);
  let alarm=first<0?null:first;
  if(late){
    alarm=null;
    for(let t=listen;t<=sim.end;t++){
      if(!quietRows.includes(sim.read(t,-4,7))){alarm=t;break;}
    }
  }
  const low="00111110",high="01000000",flag="01101001";
  const trace=queueTrace(record(word,[low,high]),["",flag,"",low,"","","",flag]);
  const events=[event(0,597+858*(2*n+1),1,"Load input",0)];
  let base=n;
  for(let pass=0;pass<2;pass++){
    const blocks=trace.at(8*base).length/8;
    for(let j=0;j<blocks;j++){
      const block=base+j,offset=572*(1+block),t=offset+11,x=592+858*(2*n-base)+offset;
      const value=sim.read(t,x,8);
      if(value!==trace.at(8*block).slice(0,8))throw Error("Unexpected eight-cell head.");
      events.push(event(t,x,8,`Pass ${pass+1} · ${value===flag?"flag":"low"}`,8*block));
      if(value===flag)break;
    }
    base+=blocks;
  }
  if(late){
    if(listen>0&&listen!==alarm&&!events.some(e=>e.tick===listen)){
      const k=events.findLast(e=>e.tick<=listen).k;
      events.push(event(listen,-4,7,"Start listening",k));
      events.sort((a,b)=>a.tick-b.tick);
    }
    return {sim,alarm,events,trace,rate:1750,seed,word,listen,limit,detector:-4,window:7,
      condition:"Report the first seven-bit word outside the 11 quiet patterns.",
      report:"Flag detected",other:"No report in preview",
      intent:"Join a running program late. At each tick read sites −4 through 2 together. Any departure from the quiet background signals a generated flag. The queue continues running.",
      scope:"Compare 011 with 000. The same fixed sites are checked on both runs. This replay tests the chosen start through the end of a finite window. The linked proof covers the original two-tick detector at site 2.",
      file:"COPPER_LYRE"};
  }
  return {...clocks,sim,alarm,events,trace,rate:1700,seed,word,
    report:"Flag detected",other:"No flag",
    intent:"A 1 writes a flag. Each flag writes two more. See the first generated heads, then listen at site 2. This example signals a marked head while the queue keeps running.",
    scope:"The eight highlighted cells reproduce a full queue head through the first flag in each of two passes. The detector works for every input length. Its language is regular (OR).",
    file:"COPPER_LYRE"};
}
// Sparse sweep of the literal queue. Width counts 8-bit records. A cyclic
// tag command still removes one bit. Show rounds here because the initial
// queue already contains over half a billion bits in the XOR preset.
function sparseTrace(width,ones){
  let p=0;
  const frames=[],seen=new Set(),rules=latchTable("0".repeat(68)+"1"+"0".repeat(68));
  while(true){
    const key=[p,width,...ones].join(",");
    frames.push({width,p,ones});
    if(width===1||seen.has(key))break;
    seen.add(key);
    ones=ones.filter(x=>x%2===p).map((x,i)=>Math.floor((x+p*(137+274*i))/2));
    const prev=p;
    p^=width%2;
    width=Math.floor((width+1)/2)+prev*137*ones.length;
  }
  return {rules,frames,end:frames.length-1,terminal:width===1,at(k){
    const {width,p,ones}=frames[k],pos=new Set(ones);
    function slice(start,n){
      return Array.from({length:Math.min(n,width*8-start)},(_,j)=>{
        const x=start+j;
        return x%8===Number(pos.has(Math.floor(x/8)))?"1":"0";
      }).join("");
    }
    const phase=4*p,head=slice(0,1);
    return {k,phase,head,length:width*8,append:head==="1"?rules[phase]:"",slice};
  }};
}
function predictProgram(word,xor){
  if(!(xor?/^[01]{2}$/:/^[01]{1,6}$/).test(word))throw RangeError("Invalid input word.");
  const pairs=xor?[word,"11"]:[...[...word].map(b=>b+"0"),"11"];
  const n=pairs.length;
  const bits=(x,length,step)=>strip(0x616731D99CED277392FC8E7F03E9C0C217n,137,x,length,step);
  const cells=[...bits(28,548*n)];
  pairs.forEach(([a,b],i)=>{cells[i*548+166]=a;cells[i*548+170]=String(1-Number(b));});
  const r=2**(Math.floor(Math.log2(9864*n+3190))+1),s=mod(n+5-r%3,3);
  const prefix=cells.join("")+bits(28,109)+"01010100111111100011100101010101000"+"0010".repeat(s);
  const later=prefix.length+4*(274*r-2982-9864*n-138*s)+2,width=later+3+4*(273*r-70);
  const end=1300+2740*(n-1),max=548*n+600;
  // The next nonzero site (28+later) and the header lie strictly outside
  // every backwards light cone of this display, including zoom and scrub.
  if(later+28<=max+end)throw RangeError("Need more initial data.");
  const seed=row("1001"+prefix,24,bits(23,137,-1));
  const sim=packedOrbit(seed,end,-600,max,undefined,-137);
  const slow=new Set([45,69,96,97,226,109,14,36,253]);
  let alarm=null,verdict="";
  for(let t=0;t<=end;t++){
    if(sim.trace[t]===sim.cell(t,0))continue;
    alarm=t;
    const value=parseInt([...sim.read(t,-1,8)].reverse().join(""),2);
    verdict=slow.has(value)?"Terminal":"Live";
    break;
  }
  const events=[event(0,194,5,"Input pins",0),...pairs.map((pair,i)=>
    event(7,196+548*i,1,`AND · ${pair}`,0))];
  const ones=[...prefix].flatMap((b,i)=>b==="1"?[i]:[]);
  const trace=sparseTrace(width,[...ones,later]);
  return {sim,seed,trace,word,alarm,events,detector:0,rate:Math.max(100,Math.ceil((alarm??end)/11)),
    report:verdict+" predicted",condition:"First mismatch at sites −137 and 0. Read sites −1 to 6.",
    intent:`Predict ${xor?"XOR":"OR"} on ${word}. At tick 7 each input pair computes AND in Rule 30. The first signal predicts whether the queue eventually reaches its repeating terminal state.`,
    scope:"This fixed test answers before the first queue command. It works for the selected input encoding only. A slow signal means terminal, a fast one means live. Both input languages are regular. The independent queue view groups two complete sweeps into one round.",
    file:"TRACK_CHIME_ANSWER"};
}
function fiveProgram(id,input){
  const single=id==="x0"||id==="y0";
  const word=id==="limited"?input:example(id)[3];
  const {seed,sim,alarm}=receiver(word,0,!single);
  const trace=queueTrace(word,bobbin);
  let events=[event(0,9,1,"Load input",0)];
  if(single){
    events=[event(0,41,1,"Input cell",0)];
    if(id==="x0")events.push(event(129,164,1,"Generated 1",2),event(265,296,5,"Only zeros left",9),
      event(1291,30,6,"Packet arrives",9),event(1318,9,1,"Return signal",9));
    else events.push(event(38,22,1,"Shield forms",0));
  }
  return {...clocks,seed,sim,alarm,events,trace,word,rate:140,report:"Halt detected",other:"Runs forever",
    intent:single?"Change just site 41 to switch between a halt and a loop. Site 2 reports a halt when it reads 0 twice in a row. The same test runs on every tick.":"Site 2 signals eventual exhaustion for any initial queue with at most two ones. The signal can arrive before the queue empties.",
    scope:single?"The signal is proved exact for both inputs. A generated 1 returns on the halting input. On the looping input a shield forms at tick 38 and blocks every report. The queue shows source states at the indicated milestones.":"The installation encodes the length and the positions of up to two ones modulo 5. These give 155 possible states, a regular language. The queue runs on its own command clock for comparison.",
    file:single?"FLARE_BOBBIN_SINGLE":"FLARE_BOBBIN_TWO"};
}
export function fixedProgram(id,input,start){
  if(id==="parity"||id==="even")return parityProgram(input??(id==="parity"?"1":"0"));
  if(["flag","quiet","late"].includes(id))return flagProgram(input??(id==="quiet"?"000":"011"),id==="late",start);
  if(id==="predict-xor"||id==="predict-or")return predictProgram(input??(id==="predict-xor"?"10":"0010"),id==="predict-xor");
  return fiveProgram(id,input??"10001");
}
function parityProgram(word){
  const sim=parityOrbit(word);
  let alarm=null;
  for(let t=12;t<=sim.end;t++){
    if(!sim.cell(t,2)&&!sim.cell(t-12,2)){alarm=t;break;}
  }
  // One-bit specialization of the frame, with scale 4 and initial phase 4.
  const segment=b=>(b+"000").repeat(5);
  const deck="0"+segment(word)+"0".repeat(29)+"1000".repeat(32)+
    "0"+segment(String(1-Number(word)))+"0".repeat(1191);
  const initial=record([...deck].map(b=>"0"+b).join("")+"0");
  const trace=queueTrace(initial,trackTable("00100"),4,160000);
  const generated=trace.at(56804).slice(1569,1);
  if(generated!==String(sim.cell(312,registerSite(312))))throw Error("Generated register bit disagrees.");
  const events=[event(0,registerSite(0),1,"Initial state",0),
    event(312,registerSite(312),1,"Generated bit",56804),
    event(7488,registerSite(7488),1,"Invert bit",56804),
    event(521660,2,1,"Arrival",56804)];
  return {sim,word,events,trace,alarm,condition:"Zero at site 2 now and 12 ticks earlier.",detector:2,lag:12,
    rate:46000,report:"Halt detected",other:"Runs forever",camera:t=>t<=7488?registerSite(t):2,
    intent:"Odd parity empties this queue. At tick 312 a Rule 30 register equals bit 1,569 of the queue after 56,804 commands. It then drives a fixed halt signal at site 2.",
    scope:"Each input bit contributes to parity, a regular language. The proof covers every length. This replay offers both one-bit inputs. The diagram follows the register until tick 7,488, then watches site 2. It reconstructs the interior of both windows from the initial cells and measured edges of one uninterrupted Rule 30 run.",
    file:"COPPER_SPINDLE"};
}
