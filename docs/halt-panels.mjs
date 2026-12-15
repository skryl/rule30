// Compare three ways to install a four-site test. The source interpreter
// below annotates the orbit. Neither scanning loop asks for a command time.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps,scan} from "./halt.mjs";
import {phase,west} from "./halt-lab.mjs";

const relay=["1","1","01"], grove=["100100100","010000","001000","","",""];
function make(n,fill,suffix=""){
  const cap=123+286*n,limit=1443+1606*n;
  const xs=Array.from({length:cap-9},(_,i)=>phase(47+i));
  fill(xs);
  return row(xs.join("")+little(176,8)+suffix+"0".repeat(limit-cap-8-suffix.length)+"1",9,west);
}

function base(m){
  let r=m,k=0;
  for(;;){
    k+=r+m;
    if(r%2)return k+(3*r-1)/2;
    r=3*r/2;
  }
}

function double(bits){
  const n=bits.length-1;
  return make(2*n,xs=>{
    // Each inserted neutral Relay block carries 1.
    const raw=bits.split("").join("1");
    for(let k=0;k<raw.length;k++)xs[143*(2*n+k)+12+(k>0)]=raw[k];
  });
}

function allTapes(w){
  const es=[],pairs=[];
  for(let i=1;i<w.length;i+=3)pairs.push([w[i],"1"]);
  for(let i=0;i<w.length;i++)if(w[i]==="1"&&i%3!==1)es.push(i%3?"0":"1");
  if(w.length%3===1){es.unshift("1");es.push("0");}
  if(w.length%3===2&&es.length){
    if(es[0]==="1"){es.shift();es.push("0");}else es[0]="1";
  }
  if(es.length%2)es.push("1");
  for(let i=0;i<es.length;i+=2)pairs.push([es[i+1],es[i]]);
  return make(w.length+2,xs=>{
    for(const [k,[b,c]] of pairs.entries()){
      const j=143*k;
      xs[j+12]=b;xs[j+13]=xs[j+17]=c;
      if(k%2){xs[j+14]=xs[j+15]=c;xs[j+16]=b==="1"?"0":"1";}
    }
  },w);
}

function setup(mode,w){
  if(mode==="qgrove"){
    if(![1,2,4,8].includes(w.length))throw Error("Enter 1, 2, 4 or 8 flag bits.");
    const m=w.length,n=base(m);
    const bits=w[0]+[...w.slice(1)].map(b=>1-b).join("")+"1".repeat(n+1-m);
    const tape="100100".repeat(m)+[...w].map(b=>grove[1+Number(b)]).join("");
    return {seed:double(bits),tape,table:grove,n,limit:n+m+1,origin:21+286*n,period:572};
  }
  if(mode==="qcut"){
    if(w.length<2||w.length>12)throw Error("Enter 2 to 12 bits. The last bit ends the tape.");
    const n=w.length-1,tape=[...w.slice(0,-1)].map(b=>b+"01").join("")+w[n];
    return {seed:double(w),tape,table:relay,n,limit:2*n+2,origin:21+286*n,period:572};
  }
  if(w.length>18)throw Error("Use at most 18 bits or − for an empty tape.");
  return {seed:allTapes(w),tape:w,table:relay,n:0,limit:w.length+2,origin:21,period:286};
}

function commands({table,tape,limit}){
  const trials=[];
  const slot=table===grove?5:1;
  let queue=tape;
  for(let j=0;trials.length<=limit;j++){
    const q=j%table.length,head=queue[0]??"0";
    if(q===slot){
      trials.push({j,head,length:queue.length});
      if(head==="1")break;
    }
    queue=queue.slice(1)+(head==="1"?table[q]:"");
  }
  return trials;
}

// The temporal detector has no access to trial boundaries or other sites.
function firstPair(sim){
  let low=false;
  for(let t=0;t<=sim.end;t++){
    const next=sim.cell(t,2)===0;
    if(low&&next)return t;
    low=next;
  }
  return null;
}

// Independent of the two-zero matcher. No predicted launch, phase
// or template. The delay contains the last eleven actual samples.
function clockBreak(sim){
  const delay=new Uint8Array(11);
  for(let t=0;t<=sim.end;t++){
    const bit=sim.cell(t,2);
    if(t>=11&&delay[t%11]!==bit)return {tick:t,old:delay[t%11],bit};
    delay[t%11]=bit;
  }
  return null;
}

export function panel(p){
  if(!/^(?:-|[01]+)(?:\/\d{1,3})?$/.test(p.word))throw Error("Use a binary input, optionally followed by / and the trial number.");
  const [letters,which]=p.word.split("/"),w=letters==="-"?"":letters;
  const config=setup(p.mode,w),{seed,tape,period,limit,origin,n}=config;
  const time=k=>24+period*k,end=time(limit)+96;
  const run=edits=>packedOrbit(seed,end,-536,origin+536,edits);
  const normal=run(),direct=scan(normal,7,"1100"),delayed=scan(normal,-2,"0011");
  const samples=commands(config),last=samples.length-1;
  const success=samples[last].head==="1";
  check(direct===(success?time(last):null)&&delayed===(success?time(last)+16:null));
  for(const [k,s] of samples.entries()){
    check(normal.read(time(k),7,4)==="110"+(1-s.head));
  }
  const trial=which===undefined?last:Number(which);
  if(trial>last)throw Error("Choose a trial from 0 through "+last+" for this input.");
  const edit=[time(trial),10],sim=p.flip?run(changes(p,edit)):normal;
  const first=p.flip?scan(sim,-2,"0011"):delayed;
  const pair=firstPair(sim),broken=clockBreak(sim);
  check((broken?.tick??null)===pair);
  if(broken)check(broken.old===1&&broken.bit===0);
  if(!p.flip)check(pair===(first===null?null:first-1));
  const veto=p.flip&&samples[trial].head==="1";
  if(p.flip)check(first===(veto?null:edit[0]+16));
  const at=(t,x,l,id,label,info,role)=>point(sim,t,x,l,taps(l),id,label,info,role);
  const deep=p.mode==="qgrove",unrestricted=p.mode==="qpanel";
  const events=[at(0,origin,unrestricted?6:1,"In",
    deep?"One cell per input flag":unrestricted?"Two passes over the tape":"Individual input sites",
    deep?"The initial queue has "+tape.length+" letters. It rewrites all "+w.length+" flags "+
      (Math.log2(w.length)+1)+" times before testing them. This installation uses the length to space the trials.":
    unrestricted?"The encoder copies input bits in two passes, with a length correction at the edges. This is the first six-site region. No report time is supplied.":
      "The actual tape is "+tape+". A blank period between positions puts the same site in charge of every decision.",
    deep?"First flag":unrestricted?"First region":"First bit")];
  const stop=p.flip?trial:last;
  // Retain every check in the scan. For a long stem, jump over the
  // middle of a run of identical misses in the interactive timeline.
  const show=new Set([0,1,trial,stop-1,stop]);
  for(let k=Math.max(0,n-1);k<=stop;k++)show.add(k);
  if(deep){
    let runs=0,r=w.length;
    for(;;){
      runs+=r+w.length;
      show.add(runs);
      if(r%2)break;
      r=r*3/2;
    }
  }
  for(let k=0;k<=stop;k++){
    if(stop>10&&!show.has(k))continue;
    const {j,length,head}=samples[k],marked=head==="1",selected=trial===k;
    const label=length===0?"Empty tape":deep&&n<=k&&k<n+w.length?"Flag "+(k-n):
      deep&&k>=n+w.length?"Growing stem":j>=tape.length?"Generated head":"Input head";
    const action=selected&&p.flip?
      (marked?" Flip the low bit here. Both detectors stay silent.":" Invert the last bit now to force the first report."):"";
    events.push(at(time(k),7,4,"#"+k,label+(length?" reads "+head:""),
      (length?"Command "+j+" has "+length+(length===1?" letter":" letters")+" left. Site 10 is the complement of the head.":
        "There is no command left. This panel also reads 1101 on an exhausted queue.")+
        action+(selected&&!p.flip?" The flip button targets this trial.":""),"Sites 7–10"));
  }
  const compareAt=edit[0]+16;
  if(pair!==null){
    events.push(at(pair-1,1,3,"Low","A zero reaches site 2",
      "Remember just the middle cell of these three. One zero alone occurs even while the receiver waits.","Sites 1–3"));
    events.push(at(pair,2,1,"00","Two zeros in one column",
      "The first missing beat. Site 2 read 1 at tick "+(pair-11)+". Now it reads 0, breaking the eleven-tick cycle. The last two samples are also 00.","Site 2"));
  }
  events.push(at(compareAt,-2,4,"Echo",first===compareAt?"First 0011":"No echo sixteen ticks later",
    first===compareAt?"The detector at sites −2 through 1 has its first match. Every preceding tick was checked.":
      veto?"The altered trajectory is now in the region proved to stay silent forever.":
        "The selected trial missed. This second detector also checks all intervening ticks.","Second test"));
  if(first!==null&&first!==compareAt)
    events.push(at(first,-2,4,"Hit","The first echo arrives",
      "This is sixteen ticks after the first 1100. The next trial has not begun.","Second test"));
  if(first===null)events.push(at(end,-2,4,"Quiet","Silence continues",
    veto?"Every future report is excluded by the one-cell veto proof.":
      deep?"The stem grows by three every six commands. The all-zero list never fires.":
      "The animation ends here. The all-time proof shows that neither detector can fire later.","Second test"));
  const replay=lesson(sim,p,events,edit,"Every trial uses the same four cells",
    "The timeline shows selected trials. Compare 1101 on a miss with 1100 on success. A diagnostic changes the last bit after this reading.",
    {direct,delayed,first,column:{first:pair,broken},compareAt,trial,mark:success?samples[last].j:null,trials:samples.length,period});
  const samplesAt=replay.regions;
  if(unrestricted){
    replay.center=()=>0;
    replay.siteAxis=true;
  }
  // Keep the watched column distinct from the selected panel or trial.
  replay.regions=t=>[[2,1,pair!==null&&(t===pair||t===pair-1)?"data":"pulse"],...samplesAt(t)];
  return replay;
}

export function columnPanel(){
  return `<div class="column-meter">
    <div><h3>Site 2 · local oscillator</h3><small>Compare the purple column with itself 11 ticks earlier.</small></div>
    <div class="column-bits"><span>Previous <b></b></span><span>Now <b></b></span></div>
    <strong data-column-state></strong>
    <div class="beat-scope">
      <span>Earlier</span><code data-older></code>
      <span>Last 11</span><code data-newer></code>
      <span data-beat></span>
    </div>
  </div>`;
}
export function displayColumn(panel,s,t){
  const box=panel.querySelector(".column-meter");
  const [last,now]=box.querySelectorAll("b"),{first,broken}=s.signal.column;
  last.textContent=t?s.cell(t-1,2):"–";
  now.textContent=s.cell(t,2);
  const hit=first!==null&&t>=first;
  // Hold the first break in the comparison while the live pair keeps moving.
  const stop=hit?broken.tick:t;
  const line=offset=>Array.from({length:11},(_,i)=>{
    const j=stop-offset-10+i;
    return j<0?"·":s.cell(j,2);
  }).join("");
  for(const [name,offset] of [["older",11],["newer",0]]){
    const bits=line(offset);
    const view=box.querySelector("[data-"+name+"]");
    view.innerHTML=bits.slice(0,10)+"<em>"+bits[10]+"</em>";
  }
  box.querySelector("[data-beat]").textContent=hit?
    "First break · "+(stop-11)+" → "+stop+" · 1 became 0":
    t<11?"Recording the first cycle":"In sync · ticks "+(t-11)+" and "+t;
  box.classList.toggle("reported",hit);
  box.querySelector("strong").textContent=hit?"First 00 at "+first:
    now.textContent==="0"?"One zero":"Waiting";
}
