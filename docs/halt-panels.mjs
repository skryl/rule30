import {returnChart,displayReturn} from "./halt-return.mjs";
import {flagChart,displayFlag} from "./halt-flag.mjs";
// Compare three ways to install a four-site test. The source interpreter
// below annotates the orbit. Neither scanning loop asks for a command time.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps,scan} from "./halt.mjs";
import {phase,west} from "./halt-lab.mjs";
import {directChart,displayDirect} from "./halt-direct.mjs";

const relay=["1","1","01"], grove=["100100100","010000","001000","","",""];
function make(n,fill,suffix=""){
  const cap=123+286*n,limit=1443+1606*n;
  const xs=Array.from({length:cap-9},(_,i)=>phase(47+i));
  fill(xs);
  return row(xs.join("")+little(176,8)+suffix+"0".repeat(limit-cap-8-suffix.length)+"1",9,west);
}

export function groveBase(m){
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
    const m=w.length,n=groveBase(m);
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

function boardChart({i,size,site,dates,settle}){
  const data=(j,n=size)=>'data-board="'+n+'/'+(j<0?"-":j)+'"';
  return `<div class="choice-chart">
    <div class="row spread"><h3>One initial change · ${size} choices</h3>
      <div class="row"><button ${data(-1)} aria-pressed="${i<0}">Reference</button>
        <button ${data(62,63)} aria-pressed="${size===63}">63</button>
        <button ${data(66,67)} aria-pressed="${size===67}">67</button>
        <button data-board="500">All 1,007 dates</button>
      </div>
    </div>
    <div class="choice-bars" aria-label="Proved first break times">${dates.map((t,j)=>
      `<button ${data(j)} style="--size:${100*t/dates.at(-1)}%" aria-pressed="${j===i}"
        aria-label="Choice ${j}, first report at tick ${t}" title="${j} · tick ${t}"></button>`).join("")}</div>
    <div class="row spread"><span>${i<0?"Protected by trial "+settle:"Choice "+i+" · site "+site}</span>
      <span>${i<0?"No break, ever":"Proved first break · "+dates[i]}</span></div>
    <small>Pick a bar to replay a different initial row. Height shows the first break time.</small>
  </div>`;
}

function spanChart({misses,start,width}){
  return `<div class="choice-chart span-chart">
    <div class="row spread"><h3>Pick a delay · 1,007 dates</h3>
      <button data-board="67/66">One-bit boards</button></div>
    <div class="row spread"><label for="span-misses">Missed trials</label>
      <output for="span-misses" data-span-output>${misses} · first break at ${width+27}</output></div>
    <input id="span-misses" type="range" min="0" max="1006" step="1" value="${misses}" style="--pct:${100*misses/1006}%">
    <div class="row spread">
      <button data-board="0">0 misses</button>
      <button data-pass="${width}">Warning · ${width}</button>
      <button data-pass="${width+27}">Break · ${width+27}</button>
      <button data-board="1006">1,006 misses</button>
    </div>
    <small>Before startup, copy ${width.toLocaleString("en-US")} cells from tick ${start.toLocaleString("en-US")} of board 67/66. Moving the slider can change many initial cells. Each extra miss adds 11 ticks.</small>
  </div>`;
}

function portChart({k,m,site,request,target},edit,flip){
  const pair=m!==undefined,max=pair?15:2048,n=pair?m:k;
  const text=pair?"Site "+site+" · "+(request?"break at ":"high at ")+target:
    k+" · first break at "+target;
  const short=flip?edit[0]+8:target;
  return `<div class="choice-chart span-chart port-chart">
    <div class="row spread">
      <h3>Period 13 · ${pair?"one starting bit":"choose the delay"}</h3>
      <button data-port="${pair?k:"2/1"}">${pair?"Every delay":"One starting bit"}</button>
    </div>
    <div class="row spread"><label for="port-depth">${pair?"Block "+m:"Quiet trials"}</label>
      <output for="port-depth" data-depth-output>${text}</output></div>
    <input type="range" id="port-depth" min="0" max="${max}" step="1" value="${n}" style="--pct:${100*n/max}%">
    <div class="row spread">
      ${pair?`<button data-port="${m}/0" aria-pressed="${!request&&!flip}">Quiet forever</button>
        <button data-port="${m}/1" aria-pressed="${request&&!flip}">Change one bit</button>`:
        `<button data-port="0">No wait</button><button data-port="2048">2,048 trials</button>`}
      <button data-pass="${short-8}">Trial · ${short-8}</button>
      <button data-pass="${short}">${flip||request?"Break":"High"} · ${short}</button>
    </div>
    <small>${flip?"Diagnostic copy · Flip site 4 after tick "+edit[0]+". The slider selects a new unedited run.":
      pair?"Both rows start with the same cells except at site "+site+". Moving one block farther adds 533 sites and 1,677 ticks.":
      "Prepare "+target.toLocaleString("en-US")+" cells before startup. Each extra trial adds 13 ticks. Lean proves the formula for every delay beyond the slider."}</small>
  </div>`;
}

function verticalPanel(){
  return `<div class="advance-signal port-lights">
    <span>Down site 0 <code data-port-three></code></span>
    <span>9 apart <code data-port-two></code></span>
    <span>Across −3…0 <code data-port-four></code></span>
  </div>`;
}

function verticalReads(scope,s,t,bits){
  const bit=i=>i<0?"·":bits[i];
  const lights=scope.querySelector(".port-lights");
  const show=(name,word,match)=>{
    const code=lights.querySelector("[data-port-"+name+"]");
    code.textContent=word;
    code.classList.toggle("match",word===match);
  };
  show("three",[bit(t-2),bit(t-1),bit(t)].join(""),"000");
  show("two",[bit(t-9),bit(t)].join(""),"00");
  show("four",s.read(t,-3,4),"0010");
}

export function columnPanel(s){
  const {site=2,bits,lag=11}=s.signal.column;
  const plot=s.signal.receiver?.route?returnChart(s):s.signal.receiver?.flag?flagChart(s):s.signal.receiver?.direct?directChart(s):s.signal.receiver?portChart(s.signal.receiver,s.edit,s.flip):
    s.signal.board?boardChart(s.signal.board):s.signal.span?spanChart(s.signal.span):"";
  const scope=bits?`<div class="station-scope">
      <div><h3>Fixed camera · site ${site}</h3>
        <small>Time runs down. Purple tracks site ${site}.${s.signal.lead?" Gold tracks site 20.":""}</small>
        <p data-time-range></p><p data-clock-news></p>
      </div>
      <div class="station-input"><small></small><div></div><p></p></div>
      <canvas width="592" height="352" role="img"></canvas>
      ${s.signal.receiver?verticalPanel():""}
      ${s.signal.lead?`<div class="advance-signal"><span>Site 20 · last 5</span>
        <code data-lead-bits></code><span data-lead-state></span></div>`:""}
    </div>`:"";
  return plot+scope+`<div class="column-meter">
    <div><h3>Site ${site} · local oscillator</h3><small>Compare this cell with itself ${lag} ticks earlier.</small></div>
    <div class="column-bits"><span>Previous <b></b></span><span>Now <b></b></span></div>
    <strong data-column-state></strong>
    <div class="beat-scope">
      <span>Earlier</span><code data-older></code>
      <span>Last ${lag===13?13:11}</span><code data-newer></code>
      <span data-beat></span>
    </div>
    ${s.signal.chorus?`<div class="beat-scope">
      <span>0 AND 2</span><code data-chorus></code><span data-heard></span>
      <span>Cycle</span><code>01101011100</code>
    </div>`:""}
  </div>`;
}
export function displayColumn(panel,s,t){
  const box=panel.querySelector(".column-meter");
  const [last,now]=box.querySelectorAll("b"),{first,broken,bits,site=2,pattern="00",lag=11}=s.signal.column;
  const read=i=>bits?bits[i]:s.cell(i,site);
  if(s.signal.chorus){
    const {joined,breaks}=s.signal.chorus;
    box.querySelector("[data-chorus]").textContent=joined.subarray(Math.max(0,t-4),t+1).join("").padStart(5,"·");
    box.querySelector("[data-heard]").textContent=t<4?"Collecting five readings":
      breaks.includes(t)?"Outside cycle · report at "+t:"Within cycle · no report at "+t;
  }
  if(bits)displayScope(panel,s,t);
  last.textContent=t?read(t-1):"–";
  now.textContent=read(t);
  const hit=first!==null&&t>=first;
  // Hold the first break in the comparison while the live pair keeps moving.
  const stop=hit?broken.tick:t;
  const count=lag===13?13:11;
  const line=offset=>Array.from({length:count},(_,i)=>{
    const j=stop-offset-count+1+i;
    return j<0?"·":read(j);
  }).join("");
  for(const [name,offset] of [["older",lag],["newer",0]]){
    const bits=line(offset);
    const view=box.querySelector("[data-"+name+"]");
    view.innerHTML=bits.slice(0,-1)+"<em>"+bits.at(-1)+"</em>";
  }
  box.querySelector("[data-beat]").textContent=hit?
    "First break · "+(stop<lag?"startup":stop-lag)+" → "+stop+" · "+broken.old+" became "+broken.bit:
    t<lag?"Recording the first cycle":"In sync · ticks "+(t-lag)+" and "+t;
  box.classList.toggle("reported",hit);
  box.querySelector("strong").textContent=hit?"First "+pattern+" at "+first:
    pattern.startsWith("1")?"Reading "+line(0).slice(-pattern.length):
    pattern==="000"&&t&&!read(t)&&!read(t-1)?"Two zeros":
    now.textContent==="0"?"One zero":"Waiting";
}

// Every pixel uses the orbit, including the cells on either side of the
// fixed column. Seeking backward also rolls back the visible history.
function displayScope(panel,s,t){
  const scope=panel.querySelector(".station-scope"),canvas=scope.querySelector("canvas");
  const {bits,site=2,first}=s.signal.column,hit=first!==null&&t>=first;
  const early=s.signal.lead;
  if(early){
    const active=early.first!==null&&t>=early.first;
    scope.querySelector("[data-lead-bits]").textContent=early.bits.subarray(Math.max(0,t-4),t+1).join("").padStart(5,"·");
    const message=scope.querySelector("[data-lead-state]");
    message.textContent=active?
      early.word+" at "+early.first+" · "+(hit?"Site 3 broke at "+first:early.forecast===t+1?"Site 3 next tick":"Site 3 in "+(early.forecast-t)+" ticks"):
      "Watch for 11100 or 01101";
    message.classList.toggle("active",active);
  }
  const ctx=canvas.getContext("2d");
  ctx.clearRect(0,0,592,352);
  const from=Math.max(0,t-21);
  for(let j=from;j<=t;j++){
    const y=16*(j+21-t);
    for(let i=-18;i<=18;i++){
      const b=s.cell(j,site+i),selected=i===0&&j===first;
      const lead=early&&site+i===20;
      ctx.fillStyle=selected||lead&&j===early.first?"#aafa82":i===0?(b?"#d5a9ff":"#664e85"):
        lead?(b?"#ffda83":"#715529"):(b?"#558c95":"#223341");
      ctx.fillRect((i+18)*16,y,14,14);
    }
  }
  canvas.setAttribute("aria-label","Site "+site+" from tick "+from+" through "+t+" reads "+bits.slice(from,t+1).join(""));
  scope.querySelector("[data-time-range]").textContent="Ticks "+from+" – "+t;
  let news,title,word,caption;
  if(s.signal.receiver){
    verticalReads(scope,s,t,bits);
    if(s.signal.receiver.direct)displayDirect(panel,s,t);
    if(s.signal.receiver.flag)displayFlag(panel,s,t);
    if(s.signal.receiver.route)displayReturn(panel,s,t);
    const {reads,firstTrial=17}=s.signal.receiver,v=reads.findLast(a=>a.t<=t);
    if(v){
      const before=t===v.t&&v.raw!==v.word;
      title="Sites 4–8 · trial "+(v.t-firstTrial)/13;
      word=before?v.raw:v.word;
      caption="At "+v.t+" · "+(before?"before edit":v.stay?"keep time":"send signal");
      news=before||v.stay?"Listening every tick":t<v.t+8?"Missing high in "+(v.t+8-t)+" ticks":"Signal received";
    }else{
      title="Sites 4–8 · live";
      word=s.read(t,4,5);
      caption="First trial at tick "+firstTrial;
      news="Waiting for 000";
    }
  }else if(s.signal.port){
    const {reads}=s.signal.port,v=reads.findLast(a=>a.t<=t);
    const effective=t===v.t?v.v:v.operand;
    title="Sites 21–27 · trial "+v.t/11;
    word=effective.toString(2).padStart(7,"0").split("").reverse().join("");
    const accepted=v.gap>0&&effective===v.operand;
    caption="Operand "+effective+" · "+(effective!==v.operand?"before edit":accepted?"accepted":"wait");
    const step=s.signal.path?.findLast(e=>e.tick<=t);
    news=step&&(!s.flip||s.edit[0]>=t)?(step.mark?"Marked read at "+step.tick:
      step.tape?"Queue "+step.tape+" · slot "+step.slot:"Queue empty"):
      accepted?"Response from tick "+v.t:"Listening every tick";
  }else if(s.arrival){
    title="Site 1 · six most recent bits";
    word=bits.slice(Math.max(0,t-5),t+1).join("").padStart(6,"·");
    caption="Listen for 111001";
    news="Reports so far · "+s.arrival.alarms.filter(a=>a<=t).length;
  }else if(s.signal.pocket){
    const {log,tick,pin}=s.signal.pocket;
    const v=log.findLast(e=>e.tick<=t);
    const key=s.signal.pocket.key;
    news=t<tick?"Queue "+v.tape+" · last test at site "+v.site:
      "Key at site "+pin+" · "+key+(s.flip&&t>tick?" → "+(1-key):"");
    title="Source queue at tick "+v.tick;
    word=v.tape||"ε";
    caption=v.tape?"Slot "+v.slot+" · read "+v.tape[0]+(v.write?" · append "+v.write:" · no write"):"Queue exhausted";
    if(t>=s.comparison){
      title="Sites −11, −8, −7, −1";
      word=[-11,-8,-7,-1].map(x=>s.cell(t,x)).join("");
      const count=s.signal.quartet.filter(k=>k<=t).length;
      caption=(s.signal.quartet.includes(t)?"Report":"Waiting")+" · "+count+" so far";
    }
  }else{
    const count=s.signal.reports.filter(r=>r<=t).length;
    news="Reports so far · "+count;
    title="Tested flags at site 0";
    word=s.signal.checks.map(v=>22*v.k+14<=t?v.operand:"·").join("");
    caption="Spatial test · 0001";
  }
  const input=scope.querySelector(".station-input");
  input.querySelector("small").textContent=title;
  input.querySelector("p").textContent=caption;
  if(input.dataset.value!==word){
    input.dataset.value=word;
    input.querySelector("div").innerHTML=[...word].map(c=>`<b>${c}</b>`).join("");
  }
  const label=scope.querySelector("[data-clock-news]");
  label.textContent=news+(hit?" · Break at "+first:"");
  label.classList.toggle("active",hit);
}
