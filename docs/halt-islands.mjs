// Stationary test and reply. Only the initial rail is compiled.
// The raw-column decoders below receive no slot, tape or source clock.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {changes,lesson,taps,little} from "./halt.mjs";
import {periodic} from "./mixer.mjs";

const rest=[15n,0x5ff5n,2n];
const change=[45n,0x17fd6fd827f5n,0x80279002n];
const trim=[66n,0x2ffadff5bfeb7fee5n,0x10002000400002n];
const emit=[54n,0x2ffadff5e69965n,0x10002106082n];
const idle=Array(4).fill(rest);
const ground=periodic(11775n,4096n,11n,14n,2161);

function plan(w){
  const n=w.length;
  const ops=Array.from({length:3*n+3},()=>[0,0]);
  ops[0]=ops[3*n+2]=[1,0];
  ops[n+1]=[Number(n%4!==2),0];
  for(let i=0;i<n;i++){
    const b=Number(w[i]);
    if(i%4===2)ops[i+1]=[b,b];
    else if(i%4===3)ops[2*n+2+i]=[b,0];
    else ops[n+2+i]=[b,i%4===1&&n%2===0?b:0];
  }
  return ops;
}

// Invert exactly the part of the west rail needed by the dependency
// cone. The terminal ground repeats every 2145 cells after its prefix.
function initialize(ops,extent){
  let c=0n,q=0n,t=0n;
  for(const [a,b] of ops){
    const head=a?[change,rest]:idle;
    const test=b?[emit,trim]:idle.concat(idle);
    for(const [n,x,y] of [...head,...test,...idle]){
      c|=x<<t;
      q|=y<<t;
      t+=n;
    }
  }
  const high=1n<<(t-1n),rail=new Uint8Array(extent);
  for(let i=0;i<extent;i++){
    const next=ground[i<16?i:16+(i-16)%2145];
    rail[i]=Number(c&1n);
    [c,q]=[((c>>1n)|(next?high:0n))^(c|q),c];
  }
  return row(rail.reverse().join("")+little(0x2a8,10),1-extent);
}

function scanColumns(sim){
  let a=0,b=0;
  const frames=[],hits=[],spatial=[];
  for(let t=0;t<=sim.end;t++){
    a=((a<<1)|sim.cell(t,1))&63;
    b=((b<<1)|sim.cell(t,2))&31;
    if(t>=5&&(a>>1)===0b11100)frames.push({t,bit:a&1});
    if(t>=4&&b===0b10100)hits.push(t);
    if(sim.read(t,1,5)==="00001")spatial.push(t);
  }
  check(hits.join()===spatial.join());
  check(hits.join()===frames.filter(f=>f.bit).map(f=>f.t-1).join());
  return {frames,hits};
}

function four(word){
  if(!/^(?:-|[01]{1,16})$/.test(word))throw Error("Enter up to 16 bits or − for the empty tape.");
  const tape=word==="-"?"":word;
  const tests=[],rules=["00","1000","",""];
  let q=tape,through=tape.length;
  for(let i=0;i<through;i++){
    const phase=i%4,one=q[i]==="1";
    if(phase===2&&one)tests.push(i);
    if(one)q+=rules[phase];
    if(i+1===tape.length)through=q.length;
  }
  // Eligible writes with the wrong phase are genuine negative replies.
  const trials=[];
  for(let i=0;i<tape.length;i++)if(tape[i]==="1"){
    if(i%4===2)trials.push({j:i,k:i+1,expected:1});
  }
  if(tape.length%2===0){
    let tail=tape.length;
    for(let i=0;i<tape.length;i++)if(tape[i]==="1"){
      if(i%4===1)trials.push({j:tail,k:tape.length+2+i,expected:Number(tail%4===2)});
      tail+=rules[i%4].length;
    }
  }
  check(trials.filter(x=>x.expected).map(x=>x.j).join()===tests.join());
  return {tape,trials,write:tape.length+2,
    intro:"The four-rule program removes one bit at a time. Phase 0 writes 00, phase 1 writes 1000, and phase 2 marks a one. Each bit is loaded once."};
}

// A literal FIFO supplies the explanatory command numbers independently
// of the Rule 30 simulation. All copying generations precede the tests.
function compare(word){
  if(!/^[01]{1,5}\/[01]{1,5}(?:\/[012])?$/.test(word))throw Error("Enter two 1–5 bit words as 111/101, optionally followed by / and depth 0–2.");
  const [x,y,level="1"]=word.split("/");
  if(x.length!==y.length)throw Error("Use the same number of bits in both lists.");
  const d=Number(level),copies=2*d+1;
  const letters=[...x].map((a,i)=>a+y[i]+"T").join(""),n=letters.length;
  const H="10000",rules=[H.repeat(3),"0100000000","0010000000","0001000000","","","00000","0000000001","",""];
  let stem=2*4**d,elapsed=0;
  for(let i=0;i<copies;i++){
    elapsed+=5*stem+10*n;
    stem=3*stem/2;
  }
  const ready=elapsed+10*(5*((stem-3)/4)+4+n)+5;
  const record=letters+"1"+"0".repeat(d)+"1"+"0".repeat(Math.floor(ready/960)+1);
  const tape=[...record].map(a=>a==="T"?"0100":a+"000").join("");
  const write=tape.length+2;
  let q=H.repeat(2*4**d)+[...letters].map(a=>rules["1T0".indexOf(a)+1]).join("");
  const trials=[];
  const size=[...letters].reduce((s,a)=>s+(a==="0"?0:a==="T"?10:5),0);
  for(let j=0;j<ready+size;j++){
    const b=q[j];
    check(b!==undefined);
    if(b==="1"){
      if(j<ready)check(j%10!==9);
      else{
        const i=trials.length,flag=i*3+2;
        trials.push({j,k:write+4*flag+1,pair:x[i]+y[i],expected:Number(j%10===9)});
      }
      q+=rules[j%10];
    }
  }
  check(trials.length===x.length);
  return {tape,trials,write,x,y,copies,ready,
    intro:"The ten-phase queue copies "+n+" flags through "+copies+" complete generations. Each pair contributes two operands and one test. The first mismatch gives the first hit."};
}

export function islands(p){
  const stream=p.mode==="qmatch",cfg=stream?compare(p.word):four(p.word);
  const {tape,trials,write,intro}=cfg,ops=plan(tape);
  check(!ops[write][1]);
  const edit=[240*write+60,7],end=240*(ops.length+1);
  const seed=initialize(ops,end+541);
  const sim=packedOrbit(seed,end,-540,540,changes(p,edit));
  const {frames,hits}=scanColumns(sim);
  check(frames.length===trials.length);
  const events=[];
  const at=(t,site,n,id,label,note,role,indices=taps(n))=>
    events.push(point(sim,t,site,n,indices,id,label,note,role));
  at(0,0,10,"In",stream?"Two strings, one running bit":"Start at the register",
    intro+" Site 0 is the last control cell. Read sites 1 and 2 immediately to its right. The initial register is at sites 7 and 9.","Register",[7,9]);
  const writes=stream?[...cfg.x].flatMap((_,i)=>[write+12*i,write+12*i+4]):[write];
  for(let i=0;i<writes.length;i++){
    const k=writes[i],t=240*k+60,a=ops[k][0];
    const bit=sim.cell(t,7);
    const desc=stream?"Pair "+(1+Math.floor(i/2))+" · "+(i%2?"right":"left")+" bit "+a:
      tape.length?"First write slot":"A silent control slot";
    at(t,7,3,stream?(i%2?"R":"L")+(1+Math.floor(i/2)):"Set",desc,
      (a?"Toggle":"Keep")+" the stored bit. Sites 7 and 9 now hold "+bit+"."+
      (i?"":p.flip?" Change only site 7 after this reading. Every remaining reply reverses.":" Try changing only site 7 after this reading."),
      "Stored bit",[0,2]);
  }
  for(const [i,f] of frames.entries()){
    const {j,k,pair,expected}=trials[i];
    check(f.t===240*k+78&&f.bit===(expected^Number(p.flip&&f.t>edit[0])));
    const explain=stream?"Pair "+(i+1)+" reads "+pair+". The number of differences so far is "+(expected?"odd.":"even."):
      (j>=tape.length?"A generated one":"An original one")+" reaches phase "+(j%4)+".";
    const note=" Command "+j+" "+(expected?"is marked.":"is unmarked.")+
      (p.flip&&f.t>edit[0]?" The edit reverses the physical reply.":"");
    at(f.t-5,1,1,"?"+(i+1),"Read the next six ticks at site 1",
      explain+" This first one can also occur outside a test. Let the five-bit header arrive.","Start of test");
    at(f.t-1,1,5,"Test","Site 1 has just read 11100",
      "A test is under way. Site 2 "+(f.bit?"simultaneously completes 10100, a hit.":"has no five-bit hit.")+
      " The next sample at site 1 gives the answer.","Spatial check");
    at(f.t,1,1,f.bit?"Hit":"Miss","Reply "+(i+1)+" · "+(f.bit?"hit":"miss"),
      explain+note+" The complete vertical message is 11100"+f.bit+".","Site 1");
  }
  at(end,1,1,"End",frames.length?"Every reply collected":"No active test",
    frames.length+" tests, "+hits.length+" hits. Both readers scanned every tick. The finite program now idles. The proof excludes later replies.","Site 1");
  const s=lesson(sim,p,events,edit,"One reply per enabled test",
    "Read downward through time at the same cell. The last bit after 11100 is the answer. The other column reports only hits.",
    {frames,hits,trials,first:hits[0]??null,compareAt:frames.find(f=>f.t>edit[0])?.t??end});
  const regions=s.regions;
  s.center=()=>0;
  s.siteAxis=true;
  s.span=64;
  s.regions=t=>[[1,1,frames.some(f=>f.t===t)?"data":"pulse"],[2,1,hits.includes(t)?"data":"pulse"],...regions(t)];
  return s;
}

export function replyPanel(){
  return `<div class="reply-scope">
    <div><h3>Two views of one test</h3>
      <small>Read left to right, oldest tick first. Site 0 is the origin.</small></div>
    <div class="reply-lines">
      <span>Site 1</span><b data-reply-one></b><span data-reply-state></span>
      <span>Site 2</span><b data-reply-two></b><span data-hit-state></span>
    </div>
    <div class="reply-history"><span>Answers so far</span><strong data-replies></strong></div>
  </div>`;
}

export function displayReplies(panel,s,t){
  const set=(key,value)=>{panel.querySelector("["+key+"]").textContent=value;};
  const read=(i,n)=>Array.from({length:n},(_,j)=>t+j<n-1?"·":s.cell(t+j+1-n,i)).join("");
  const one=read(1,6),two=read(2,5);
  const reply=one.startsWith("11100"),header=one.endsWith("11100"),hit=two==="10100";
  set("data-reply-one",one);
  set("data-reply-two",two);
  set("data-reply-state",reply?(one[5]==="1"?"Hit · 1":"Miss · 0"):header?"Test ready":"Waiting");
  set("data-hit-state",hit?"Hit":"No hit");
  const history=s.signal.frames.filter(f=>f.t<=t).map(f=>f.bit);
  set("data-replies",history.join(" ")||"–");
  const box=panel.querySelector(".reply-scope");
  box.classList.toggle("sent",reply);
  box.classList.toggle("armed",header);
  box.classList.toggle("matched",hit);
}
