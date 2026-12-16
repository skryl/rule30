// A single fixed receiver. Every test comes from the evolving row.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps} from "./halt.mjs";
import {runwayBits} from "./halt-trials.mjs";
import {west,tail,choices} from "./halt-chord-data.mjs";

const delays=[0n,0n,0x282828a8282828a8282828a8282828a8n,0x11001100110001001100110011000100n];
const delay=n=>delays.findIndex(m=>m>>BigInt(n)&1n);
const seedOf=(n,width=20)=>row(west+little(n,width),-4,tail);

// This detector has no access to the seven-cell operands.
function listen(sim){
  const bits=new Uint8Array(sim.end+1),reports=[],spatial=[];
  let last=0,broken=null,diff=-1;
  for(let t=0;t<=sim.end;t++){
    const b=sim.cell(t,3);
    bits[t]=b;
    last=(last*2+b)&31;
    if(last===29&&t>=4)reports.push(t);
    if(sim.read(t,0,5)==="11011")spatial.push(t);
    if(t>=11&&bits[t-11]!==b){
      if(!broken)broken={tick:t,old:bits[t-11],bit:b};
      diff=t;
    }
    if(broken&&t>=broken.tick+44)check(t-diff<=33);
  }
  const first=reports[0]??null;
  check(reports.length<=1&&reports.join()===spatial.join());
  check(first===(broken?.tick??null)&&(!broken||!broken.old&&broken.bit));
  return {first,broken,bits,site:3,pattern:"11101"};
}

// Preparation only. Sample the same positive board after some of its
// misses. Only the warning cone is needed to restart from tick zero.
let source;
function restart(misses){
  if(misses>1006)throw Error("Choose 0 through 1006 misses before the successful trial.");
  const {plain,sites}=choices[67],start=11*(1006-misses),width=11*misses+5;
  source??=packedOrbit(seedOf(plain^(1n<<BigInt(sites[66]-1))),11066,21,11091);
  const data=source.read(start,21,width),neutral=little(0x1aaa5a8en,35);
  const body=(neutral.slice(0,20)+data+neutral.slice(20+width)).padEnd(35+width,"0");
  const seed=row(west+body,-4,tail);
  return {seed,end:width+117,span:{misses,start,width},expected:width+27};
}

function setup({mode,word}){
  if(mode==="qchord"){
    if(/^\d{1,4}$/.test(word))return restart(+word);
    const m=/^(63|67)\/(-|\d{1,2})$/.exec(word);
    if(!m)throw Error("Enter 0–1006 misses, a board choice like 67/4 or a reference like 63/-.");
    const size=+m[1],board=choices[size],i=m[2]==="-"?-1:+m[2];
    if(i>=size)throw Error("Choose 0 through "+(size-1)+" on this board.");
    const site=board.sites[i],x=i<0?board.plain:board.plain^(1n<<BigInt(site-1));
    return {seed:seedOf(x),end:11*(board.settle+10)-1,
      board:{...board,size,i,site},expected:board.dates[i]??null};
  }
  if(word==="LATE")return {seed:seedOf(0x21a5a8en),end:1759,edit:[1353,22],expected:1385};
  const m=/^LIVE(?:\/(\d{1,4}))?$/.exec(word);
  if(m){
    const j=+(m[1]??123);
    if(j>1200)throw Error("The simulator shows live trials 0 through 1200.");
    return {seed:seedOf(0x1aaa5a8en),end:11*Math.max(j+12,160)-1,edit:[11*j,22],expected:null};
  }
  if(!/^[01]{1,40}$/.test(word))throw Error("Use LATE, LIVE, LIVE/123 or 1 through 40 binary digits.");
  const v=BigInt("0b"+[...word].reverse().join(""));
  return {seed:seedOf(0x1aaa5a8en^(v<<20n),35+word.length),end:1759};
}

function portReads(sim,edit){
  const reads=[];
  let arrival=null;
  for(let t=0;t<=sim.end;t+=11){
    const raw=sim.read(t,21,7);
    const v=parseInt([...raw].reverse().join(""),2);
    const operand=edit&&t===edit[0]?v^2:v;
    const gap=delay(operand);
    reads.push({t,raw,v,operand,gap});
    if(gap>0){arrival=t+11*gap+10;break;}
  }
  return {reads,arrival};
}

// Site 20 has its own period and two possible warning words. This listener
// uses neither the trial count nor the eventual reading at site 3.
function warning(sim){
  const bits=new Uint8Array(sim.end+1);
  let mask=0,first=null,forecast=null,word=null,last=-1;
  for(let t=0;t<=sim.end;t++){
    bits[t]=sim.cell(t,20);
    mask=(mask*2+bits[t])&31;
    if(first===null&&t>=4&&(mask===28||mask===13)){
      first=t;
      forecast=t+(bits[t]?35:27);
      word=mask.toString(2).padStart(5,"0");
    }
    if(first===null)check(bits[t]===((0x66f>>(t%11))&1));
    if(t>=11&&bits[t]!==bits[t-11])last=t;
    if(first!==null){
      const size=word==="11100"?80:88;
      if(t>=first+size-1)check(t-last<=size-12);
      if(t>=forecast+62)check(t-last<=46);
    }
  }
  return {first,forecast,word,bits};
}

export function freeClock(p){
  const {seed,end,board,span,edit,expected}=setup(p);
  const sim=packedOrbit(seed,end,-540,Math.max(560,board?.site??0)+180,edit?changes(p,edit):null);
  const column=listen(sim),first=column.first,lead=warning(sim);
  check(first===(lead.forecast<=end?lead.forecast:null));
  const {reads,arrival}=portReads(sim,p.flip&&edit);
  check(first===(arrival!==null&&arrival<=end?arrival:null));
  const ref=edit&&p.word!=="LATE"?edit[0]+(edit[0]%22?32:43):1385;
  if(expected!==undefined)check(first===(edit&&p.flip?(expected===null?ref:null):expected));
  const selected=reads.at(-1);
  const events=new Map();
  function put(t,x,n,id,title,info,role){
    events.set(t,point(sim,t,x,n,taps(n),id,title,info,role));
  }
  const summary=span?"Start from "+span.width+" cells copied at tick "+span.start+" of board 67/66. No cells change by hand during the run.":
    board?.site?"Only site "+board.site+" differs from the reference. The marked cell is part of the initial row.":
    board?"This reference eventually enters the protected cycle of 42 and 79.":"The receiver occupies the same western cells in every run.";
  put(0,board?.site??3,1,"In",board?.site?"Change site "+board.site+" before startup":"Watch the waiting rhythm",
    summary+" Read site 3 on every tick. The first extra high completes 11101.",board?.site?"Initial bit":"Site 3");

  const test=(k,id)=>{
    const r=reads[k];
    if(!r)return;
    const turn=r.operand!==r.v;
    const why=turn?"The diagnostic copy inverts site 22 after this reading. "+r.v+" becomes "+r.operand+". ":
      "Site 21 is the low bit. The seven cells read "+r.v+". ";
    put(r.t,21,7,id,"Trial "+k+" · "+(r.gap<0?"wait":"trigger"),
      why+(r.gap<0?"The receiver resets. Eleven ticks later it tries again.":
        "A signal takes "+(11*r.gap+10)+" ordinary ticks to change the oscillator."),"Sites 21–27");
  };
  if(reads.length>1)test(1,"Next");
  if(reads.length>4)test(3,"Read");
  if(arrival!==null){
    const k=reads.length-1;
    if(k>1)test(k-1,"Last");
    test(k,"Send");
    if(arrival-10<=end)put(arrival-10,7,5,"Gate","The five-cell test succeeds",
      "The accepted operand has reached sites 7 through 11. Ten ticks remain until the extra high.","Five cells");
    if(arrival-1<=end)put(arrival-1,0,5,"Near","One tick to go",
      "Sites 0 through 4 show 10001. Site 3 still has its normal value.","Five cells");
  }
  if(edit)test(edit[0]/11,"Bit");
  if(lead.first!==null)put(lead.first,20,1,"Warn","The clock at site 20 breaks first",
    "The five readings "+lead.word+" predict the site 3 report at tick "+lead.forecast+
    ". The eleven-tick rhythm at site 20 never returns.","Site 20");
  if(first!==null){
    put(first,3,1,"High","An extra high at site 3",
      "The first 11101 down the column ends now. Across this same row sites 0 through 4 read 11011. Neither test fires again.","Site 3");
    if(first+3<=end)put(first+3,0,5,"After","Five zeros after the break",
      "The clock can never keep its original eleven-tick period for 45 consecutive samples again.","Five cells");
  }

  if(edit){
    if(edit[0]>=22)test(edit[0]/11-1,"Last");
    if(first===null)put(ref,3,1,"Low","The clock stays low at this phase",
      "Compare the same tick on the other run. The entire rhythm survives here, including every later tick.","Site 3");
  }else if(board&&board.i<0){
    test(board.settle,"Safe");test(board.settle+1,"Other");
  }
  if(!events.has(end))put(end,3,1,"End",first!==null?"The old rhythm stays broken":
    expected===undefined?"End of this replay":"The rhythm continues forever",
    first!==null?"The proof excludes a return to the old period in any later window of 45 ticks.":
    expected===undefined?"A finite run without a signal leaves the infinite question open.":
    "Lean proves that every later sample stays in phase. The window here shows a finite part of that trace.","Site 3");
  const signal={column,first,board,span,lead,port:{reads,arrival},compareAt:edit?ref:first??end};
  const view=lesson(sim,p,[...events.values()],edit,"Sample the evolving row",
    "The seven-cell input comes from the simulation. A five-bit history of site 3 detects the break on its own.",signal);
  const regions=view.regions;
  view.center=t=>t===0&&board?.site?board.site:12;
  view.siteAxis=true;
  view.regions=t=>[[3,1,"pulse"],[20,1,"data"],...(t%11===0&&t<=selected.t?[[21,7,"data"]]:[]),...regions(t)];
  return view;
}

// Reconstruct the moving queue visits for the guide. The stationary
// listener above operates on the raw orbit before this guide runs.
function visits(w,x,end,kind="octal"){
  const evolve=t=>{
    let z=x;
    for(let i=0;i<t;i++)z^=(z>>1n)|(z>>2n);
    return z;
  };
  const original=kind==="octal",binary=kind==="qbinary";
  const stamp=original?(k,s)=>2*8**k*age(s):binary?
    (k,s)=>2**k*(5+2*[...s].reduceRight((v,b)=>1+Number(b)+2*v,0)):
    (k,s)=>4**k*2*(1+[...s].reduceRight((v,b)=>1+Number(b)+4*v,0));
  const path=[],start=stamp(0,w);
  let tape=w;
  for(let j=0;;j++){
    const tick=stamp(j,tape)-start;
    if(tick>end)return path;
    const slot=j%(original?3:2),mark=slot===(original?1:0)&&tape.startsWith("1");
    const stride=original?4*8**j:binary?2*2**j:2*4**j;
    const distance=tape?(evolve(stride)^x).toString(2).length-1:0;
    const site=(original?54:binary?60:49)+distance+tick,raw=Number(evolve(tick)>>BigInt(distance)&1n);
    path.push({tick,site,tape,mark,raw,slot,generated:j>=w.length&&!!tape});
    if(!tape||mark)return path;
    tape=tape.slice(1)+(tape[0]==="1"?(original?["1","",""]:["","10"])[slot]:"");
  }
}

export function triggerClock(p){
  if(!/^(?:-|[01]{1,2}|1\/1|11\/1)$/.test(p.word))
    throw Error("Use − for empty, one or two bits, 1/1 to edit the writer, or 11/1 to edit the distant read.");
  const [letters,option]=p.word.split("/"),w=letters==="-"?"":letters;
  const x=runwayBits(w),seed=seedOf(0x6a4b24a1a5a8en|(x<<53n),90);
  const edit={"1":option?[0,86]:[98,176],"01":[6,81],"11":option?[770,848]:[0,78]}[w];
  const end=1100,sim=packedOrbit(seed,end,-540,1550,changes(p,edit));
  const column=listen(sim),port=portReads(sim),first=column.first;
  const path=visits(w,x,end),ref={"1":648,"01":395,"11":901}[w]??null;
  const cut=edit&&p.flip,far=w==="11"&&option;
  check(first===port.arrival&&first===(cut&&!far?null:ref));
  const events=[];
  function at(t,x,n,id,title,info,role){
    events.push(point(sim,t,x,n,taps(n),id,title,info,role));
  }
  for(const {tick,site,tape,mark,slot,raw,generated} of path){
    if(cut&&tick>edit[0])break;
    if(!tape){
      at(tick,3,1,"End","No more data","The tape is empty. No 1 appeared in slot 1. The waiting clock continues.","Site 3");
      break;
    }
    check(sim.cell(tick,site)===raw);
    const dataBit=raw===+tape[0]?"The cell stores the bit directly. ":"This tap stores its complement. ";
    const text=slot===0?(tape[0]==="1"?"Write a new 1 at the back. ":"Discard the zero. "):
      mark?"This is a 1 in the marked slot. ":slot===2?"The write came back in slot 2, so it passes unmarked. ":
      "A zero in slot 1 passes unmarked. ";
    const detail=tick===770&&mark?"Even the fastest possible influence from here arrives too late for tick 901. ":
      tick===98?"Invert just this bit and the rhythm lasts forever. ":"";
    const flipped=cut&&tick===edit[0];
    const invert=flipped?"After this reading invert just site "+edit[1]+". ":"";
    const initial=w==="11"&&!option&&tick===0;
    at(tick,initial?78:site,1,tick===0?"In":mark?"Mark":generated?"New":"Read",
      "Slot "+slot+" · "+(generated?"generated ":"")+"head "+tape[0],
      "Queue "+tape+". "+(initial?"Site 78 holds the second bit. The head is at site 86. ":dataBit)+text+detail+invert,
      initial?"Second bit":"Head tap");
  }
  if(first!==null){
    const r=port.reads.at(-1);
    at(r.t,21,7,"Send","Operand "+r.v+" reaches the receiver",
      "Site 21 is the low bit. This is the first accepted operand. The response takes "+(first-r.t)+" ticks.","Sites 21–27");
    at(first-1,0,5,"Near","One tick left","Site 3 is low. The last four readings there spell 1110.","Sites 0–4");
    at(first,3,1,"High","An extra high completes 11101",
      "Sites 0 through 4 also read 11011. Both tests fire exactly once."+
      (far?" Changing the distant head has no effect on this signal.":""),"Site 3");
  }else if(cut){
    at(ref,3,1,"Low","The extra high never comes",
      "The unchanged run breaks here. The single edit protects the rhythm forever.","Site 3");
  }
  at(end,3,1,"Later",first!==null?"The old rhythm stays broken":"The rhythm repeats forever",
    first!==null?"Every later window of 45 samples violates the old period.":
    "No future tick can break this cycle. The simulation stops here, and Lean covers the remaining ticks.","Site 3");
  const signal={column,first,port,path,compareAt:ref??end};
  const view=lesson(sim,p,events,edit,"Follow a single written bit",
    "The moving guide labels commands. The fixed detector only sees site 3.",signal);
  view.siteAxis=true;
  return view;
}

// Two more installations run the same two-rule queue (ε, 10). The only inputs to
// the encoder are the literal tape and the choice of digit representation.
function retryBits(w,binary){
  if(binary){
    if(!w)return 0x100553be04n;
    if(!/^0[01]0[01]{1,2}$/.test(w))throw Error("Use −, 0b0c or 0b0cd with b, c and d each 0 or 1.");
    const bits=0x100553be06n|(BigInt(w[1])<<32n)|(BigInt(w[3])<<29n);
    return w.length===4?bits:(bits^0x5e4a14cn)|(BigInt(w[4])<<27n);
  }
  if(!/^[01]{0,3}$/.test(w))throw Error("Enter up to three bits, or − for empty.");
  const [a,b,c]=[...w.padEnd(3,"0")].map(BigInt);
  let bits=0x1c1768ec78n|(a<<33n)|(b<<30n);
  if(w.length<2)bits^=0x20000n;
  if(w.length%2)bits^=0x84433n;
  if(w.length===3)bits^=(a^c)<<(a?(b?25n:21n):27n);
  return bits;
}

// Index a diagnostic copy by the command to change. Some alternatives
// change a literal tape bit before the first update, away from the head.
const edits={
  qfour:{"01":[[204,280],[4,83],[0,79]],"11":[[0,82]],"001":[[20,96]],"011":[[780,856],[0,76]]},
  qbinary:{"0001":[[157,244],[21,110]],"0100":[[169,256],[3,95]],"0101":[[665,752]],
    "00001":[[45,132]],"00011":[[285,372]],"01001":[[297,384]],"01011":[[1305,1392]]},
};
export function retriedClock(p){
  const m=/^(-|[01]+)(?:\/([12]))?$/.exec(p.word);
  if(!m)throw Error("Use − or a binary tape. Add /1 or /2 only for an available diagnostic.");
  const w=m[1]==="-"?"":m[1],binary=p.mode==="qbinary",x=retryBits(w,binary);
  const edit=edits[p.mode][w]?.[+(m[2]??0)];
  if(m[2]&&!edit)throw Error("No such diagnostic on this tape. Remove the slash and try again.");
  const seed=seedOf(binary?0x995825fa1a5a8en|(x<<59n):0x386a8e1a5a8en|(x<<48n));
  const end=1759,run=change=>packedOrbit(seed,end,-540,2000,change);
  const cut=!!(p.flip&&edit),sim=run(changes(p,edit));
  const column=listen(sim),port=portReads(sim),first=column.first;
  const ref=cut?listen(run()).first:first;
  check(first===port.arrival);
  const path=visits(w,x,end,p.mode),events=[];
  const marked=path.at(-1).mark;
  check((ref!==null)===marked);
  const far=edit&&edit[0]+edit[1]-4>ref;
  const shifted=!binary&&w==="11";
  if(cut)check(far?first===ref:shifted?first>ref:first===null);
  function at(t,x,n,id,title,info,role){
    events.push(point(sim,t,x,n,taps(n),id,title,info,role));
  }
  for(const [i,{tick,site,tape,mark,slot,raw,generated}] of path.entries()){
    if(cut&&tick>edit[0])break;
    if(!tape){
      at(tick,3,1,"Empty","The queue is empty",
        "There are no more commands. The receiver keeps waiting forever.","Site 3");
      break;
    }
    check(sim.cell(tick,site)===raw);
    const write=slot===1&&tape[0]==="1",selected=edit?.[0]===tick,initial=selected&&site!==edit[1];
    const read="Queue "+tape+". Site "+site+" reads "+raw+
      (raw===+tape[0]?", the head bit. ":", the complement of the head bit. ");
    const what=mark?"The marked slot reads a 1. ":write?"Remove the 1 and append 10. ":
      slot?"A zero in the writing slot adds nothing. ":"Discard the zero and wait for the next visit. ";
    const change=selected?(initial?"The highlighted input bit is at site "+edit[1]+". ":"")+
      (far?"Even the fastest signal from this cell cannot reach the receiver by tick "+ref+". ":"")+
      (cut?"Invert this one cell after sampling. The guide stops here.":"Use Flip to test this cell."):"";
    at(tick,initial?edit[1]:site,1,mark?"Mark":write?"Write":slot?"Skip":"Miss",
      (slot?"Writer":"Visit "+(1+i/2))+" · "+(generated?"generated ":"")+"head "+tape[0],
      read+what+change,initial?"Input bit":"Head tap");
  }
  if(cut&&first!==ref){
    at(ref,3,1,"Low",first===null?"The clock keeps time":"The alarm moves later",
      "The original clock breaks now. "+(first===null?"The edited copy stays in phase forever.":
        "Changing the first bit gives the input 01. A later write supplies the marked one."),"Site 3");
  }
  if(first!==null){
    const r=port.reads.at(-1);
    at(r.t,21,7,"Send","Operand "+r.v+" reaches the receiver",
      "The previous "+r.t/11+" trials all missed. Site 21 is the low bit. The signal takes "+(first-r.t)+" ticks.","Sites 21–27");
    at(first-1,0,5,"Near","One tick left","The four most recent samples at site 3 spell 1110.","Sites 0–4");
    at(first,3,1,"High","An extra high completes 11101",
      "A second check across sites 0 through 4 reads 11011. Both events are unique."+
      (far?" The distant head is too late to explain this report.":""),"Site 3");
  }
  const busy=!marked&&path.at(-1).tape;
  at(end,3,1,"Later",first!==null?"The old rhythm stays broken":busy?"Writes keep coming":"In phase forever",
    first!==null?"Every subsequent window of 45 samples breaks period eleven.":
      busy?"The queue keeps generating data. Every later marked slot sees zero. Site 3 stays on its eleven-tick rhythm.":
        "The simulator stops here. The proof covers every future tick.","Site 3");
  const signal={column,first,port,path:cut?path.filter(e=>e.tick<=edit[0]):path,compareAt:ref??end};
  const view=lesson(sim,p,events,edit,"Try the marked slot again",
    "The guide follows the moving queue. The alarm only watches the five latest bits at site 3.",signal);
  view.siteAxis=true;
  return view;
}
