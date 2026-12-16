// Five visits to one stationary receiver. The generated data file
// contains only the instruction strips and eight initial word codes.
import {row} from "./engine.mjs";
import {unpack} from "./holly.mjs";
import {holly} from "./holly-data.mjs";
import {stock} from "./four-station-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const {words,packets,period:P}=stock;
const A=64012,mark=1291,tail=4*P+64061;
const vertical=Array.from({length:18080},(_,t)=>t===326?"0":holly.rhythm[(13+10*t)%101]).join("");
const spatial=unpack(holly.pattern,18447),programs={};
const advance=(word,op)=>{
  const [a,b,c,d]=[...word].map(Number);
  return word.slice(1)+(word.slice(1)==="100"?a^Number(op==="N"):Number(b+c+d>=2));
};

export function fourSeed(word){
  const [input,choice]=word.split("/");
  const first=choice==="C"?"C":"N";
  const west=programs[first]??=unpack(stock[first],5*P);
  return {initial:row(west+packets[words.indexOf(input)],-5*P),
    changes:choice==="X"?new Map([[A,2571]]):null};
}

export function fourRun(p){
  const [input,choice=""]=p.word.split("/");
  if(!words.includes(input)||!(/^[01]{4}(?:\/C)?$/.test(p.word)||p.word==="0100/X"))
    throw Error("Use 0100, 1100, 1001, 0010, 1000, 0000, 0001 or 1010. Add /C for an initial copy, or try 0100/X.");
  const edit=choice==="X",first=choice==="C"?"C":"N",program=first+"NNNN";
  const {initial,changes}=fourSeed(p.word);
  const sim=packedOrbit(initial,tail,-980,2700,changes,-850);
  const trace=sim.trace.join(""),matches=[],events=[],visits=[];
  for(let i=trace.indexOf(vertical);i>=0;i=trace.indexOf(vertical,i+1))matches.push(i);
  const note=(...args)=>events.push(point(sim,...args));
  let expected=input;
  for(let k=0;k<5;k++){
    const t=k*P,packet=sim.read(t,0,11);
    const index=packets.findIndex(code=>packet.startsWith(code)),bits=words[index];
    check(bits===expected);
    const trigger=bits==="0000",flip=edit&&!k,op=program[k];
    const context=bits.slice(1)==="100",base=flip?"1100":bits,next=advance(base,op);
    const admitted=t+(op==="N"?65416:65312),place=op==="N"?1918:1966;
    const visit={t,bits,op,next,admitted,place,context,flip};
    visits.push(visit);
    note(t,0,packets[index].length,[4,6,7],"Turn "+k,(k?"Back at 0 · ":"Queue ")+bits,
      "The packet at site 0 encodes "+bits+" with the head on the left. Eight different packets can return, enough to store three independent bits.","Packet");
    const match=sim.read(t+965,-18929,18447)===spatial;
    check(trigger===match&&trigger===matches.includes(t+965));
    note(t+965,-850,1,[0],"Panel",match?"The stop word is present":"The stop word is absent",
      "The spatial test compares 18,447 fixed cells. This tick also begins the window of the single-site test.","Site −850");
    const beat=sim.cell(t+mark,-850);
    check(beat===Number(!trigger));
    note(t+mark,-850,1,[0],"Beat",beat?"The high arrives":"The clock misses a high",
      "Compare the same cell every 69,537 ticks. A miss signals the reserved 0000 state. The queue still contains four slots.","Site −850");
    note(t+19044,-850,1,[0],"Scan",match?"Full vertical word":"No vertical match",
      "Test the last 18,080 ticks of one cell. The first full match gives a phase-independent alarm.","Site −850");
    const contact=sim.cell(t+A,2571);
    if(context)check(contact===+bits[0]);
    note(t+A,2566,6,[5,0],flip?"Edit":"Contact",flip?"Flip the head contact after this row":
      context?"The head controls the next write":"The waiting bits control the write",
      flip?"This diagnostic changes only site 2571 at tick 64,012. The ordinary 1100 run reaches the same clock trace.":
      context?"The three waiting bits are 100. The raw value at 2571 is the head. "+(op==="N"?"Invert":"Copy")+" it for the new tail.":
      "The three waiting bits are "+bits.slice(1)+". Their majority supplies the new tail. The first highlighted site is unused.","Contact · last");
    const head=sim.cell(t+64043,2560);
    const observed=String(head)+(1-sim.cell(t+64049,2547))+sim.cell(t+64023,2556)+(1-sim.cell(t+A,2566));
    check(observed===base);
    note(t+64043,2560,1,[0],"Head",k===4?"Reread the first write · "+head:"Head "+head,
      k===4?"This bit was appended four turns ago. Its three moves toward the front have now brought it back to the head.":
      "Read the head directly at 2560. The arriving word is decoded from four physical samples taken within 37 ticks.","Head");
    if(k===4){
      check(head===visits[0].write);
      break;
    }
    visit.write=1-sim.cell(admitted,place);
    check(visit.write===+next[3]);
    note(admitted,place,1,[0],"Write","Append "+visit.write+" · "+next,
      "Site "+place+" stores the new tail in complemented form. The next visit will bring the three waiting bits forward by one place.","Inverted");
    expected=next;
  }
  check(matches.length===visits.filter(v=>v.bits==="0000").length);
  note(tail,2560,1,[0],"End","The same bit is back",
    "The stationary loop reuses one compact store. Scaling it to an unbounded queue is still open.","Site 2560");
  return finish(sim,{...p,flip:false},events,{span:88,siteAxis:true,canFlip:false,comparison:2*P+mark,
    fourStation:{input,choice,visits,trace,matches}});
}

export function fourPanel(s){
  const pick=(word,l)=>`<button data-loop-input="${word}" data-loop-at="0" aria-pressed="${s.word===word}">${l}</button>`;
  return `<div class="choice-chart loopback-chart cadence-chart">
    <div class="row spread"><h3>Stationary queue</h3><span data-four-round></span></div>
    <div class="row">${pick("0100","0100 · cycle")}${pick("1100","1100 · stop")}
      ${pick("0100/C","Copy first")}${pick("0100/X","Flip contact")}</div>
    <div class="four-register">${["Head","Second","Third","Tail"].map((x,i)=>
      `<div><span>${x}</span><b data-four-slot="${i}"></b></div>`).join("")}</div>
    <small data-four-follow></small>
    <div class="row"><span>Trace one bit</span>${[[64012,"Contact"],[65416,"Write"],[P,"Tail"],[2*P,"Third"],[3*P,"Second"],[4*P+64043,"Head"]].map(([t,title])=>
      `<button data-pass="${t===65416?s.fourStation.visits[0].admitted:t}">${title}</button>`).join("")}</div>
    <div class="reel-record">
      <div><h3>Site −850</h3><b data-four-beat></b></div>
      <div><span>Last 13 ticks</span><b data-four-bits></b></div>
      <div><span>First missed high</span><b data-four-miss></b></div>
      <div><span>Full vertical word</span><b data-four-alarm></b></div>
    </div>
    <div class="row"><span>Inspect</span><button data-pass="${2*P+mark}">Third beat</button>
      <button data-pass="${2*P+19044}">Complete scan</button></div>
    <small>Only eight words can return. The alarm marks 0000, a reserved four-slot state.</small>
  </div>`;
}

export function displayFour(panel,s,t){
  const {visits,trace,matches,choice}=s.fourStation;
  const k=Math.floor(t/P),v=visits[k];
  const written=t>=v.admitted,idx=k+Number(written);
  const set=(key,value)=>panel.querySelector("[data-four-"+key+"]").textContent=value;
  const queue=written?v.next:v.flip&&t>A?"1100":v.bits;
  const last=visits.findLast(a=>a.t+mark<=t);
  const miss=matches.length?matches[0]+326:Infinity;
  const trial=choice==="X"?" · diagnostic":"";
  set("round",`Turn ${k} · ${v.op}${trial}`);
  for(const e of panel.querySelectorAll("[data-four-slot]")){
    const i=+e.dataset.fourSlot;
    e.textContent=queue[i];
    e.parentElement.classList.toggle("travel",idx>0&&i===4-idx);
  }
  set("follow",!idx?trial?"The contact will change once at tick 64,012.":
    "Follow the first write from tail to head.":
    idx===4&&t>=4*P+64043?"Reread at 2560. The original write is the head again.":
    `The first write was ${visits[0].write}. It is now ${["","at the tail","third","second","at the head"][idx]}.`);
  set("bits",trace.slice(Math.max(0,t-12),t+1));
  set("beat",!last?"Waiting":trace[last.t+mark]==="1"?"High":"Missing high");
  set("miss",miss<=t?"Tick "+miss:"None so far");
  set("alarm",miss+17753<=t?"Tick "+(miss+17753):"Quiet");
}

// The tag orbit starts at the first head contact. The two ordinary
// seeds share every bit except site 2571. The /X case edits a later one.
let template;
export function tagSeed(word){
  const pin=2571-stock.left;
  const xs=template??=unpack(stock.initial,stock.length);
  check(xs[pin]==="0");
  return {initial:row(xs.slice(0,pin)+(1-Number(word[0]))+xs.slice(pin+1),stock.left),
    changes:word==="10/X"?new Map([[3*P,2571]]):null};
}

export function tagRun(p){
  if(!["10","00","10/X"].includes(p.word))throw Error("Use 10, 00 or 10/X to flip a generated head.");
  const trial=p.word==="10/X",{initial,changes}=tagSeed(p.word);
  const end=5*P+61;
  const sim=packedOrbit(initial,end,-980,2710,changes,-850);
  const trace=sim.trace.join(""),matches=[],events=[],turns=[];
  const note=(...args)=>events.push(point(sim,...args));
  for(let i=trace.indexOf(vertical);i>=0;i=trace.indexOf(vertical,i+1))matches.push(i);
  const rawPin=sim.cell(0,2571),word=(1-rawPin)+"0";
  check(word===p.word.slice(0,2));
  let current=word;
  const display=a=>a||"ε";
  for(let k=0;k<=5;k++){
    const t=k*P,phase=k%3,changed=trial&&k===3;
    if(k===0||k===3&&current){
      const contact=sim.cell(t,2571);
      check(String(1-contact)===current[0]);
      note(t,2571,1,[0],changed?"Edit":"Contact",!k?"Initial tape "+word:"The generated one returns",
        !k?"The two initial rows differ here alone. Complement the contact to read the first head. The other bit is zero.":
        changed?"Flip the generated head after this sample. Only one physical cell changes.":"This head is the second one appended on turn zero. It will control the next append at this same site.","Contact");
    }
    if(changed)current="00";
    const raw=k?""+sim.cell(t+31,2560)+(1-sim.cell(t+37,2547))+sim.cell(t+11,2556)+(1-sim.cell(t,2566)):current==="10"?"0100":"1100";
    const tape=[...raw].map(c=>1-Number(c)).join("").replace(/1+$/,"");
    check(tape===current);
    const append=tape[0]==="1"&&!phase?"110":"";
    const next=tape.slice(1)+append;
    turns.push({t:t+(k?37:0),k,phase,raw,tape,append,next});
    if(k){
      note(t+31,2560,1,[0],"Head",tape?"Head "+tape[0]:"Empty padding",
        "Complement the cell at 2560. Combine it with the other three samples to read the queue.","Inverted");
      note(t+37,2547,1,[0],"Tape "+k,"Tape "+display(tape),
        "The four slots read "+raw+". Complement them and trim trailing ones. The local clock detector does not need this decoding.","Second");
    }
    if(k===5)break;
    if(!phase&&tape){
      check(sim.cell(t+1404,1918)===Number(!append));
      note(t+1404,1918,1,[0],"Write",append?"Issue 110":"No issue",
        append?"The surviving zero comes before three new bits. The next two commands only delete.":"A zero head does not append. Only the last old zero remains.","Write");
    }
    const at=t+6490,hit=!next;
    check((sim.read(at,-18929,18447)===spatial)===hit&&matches.includes(at)===hit);
    check(sim.cell(at+326,-850)===Number(!hit));
    const token=sim.read(t+5525,0,11),entry=packets.findIndex(q=>token.startsWith(q));
    check(entry>=0&&[...words[entry]].map(c=>1-Number(c)).join("").replace(/1+$/,"")===next);
    note(t+5525,0,11,[4,6,7],"Return","The next tape returns · "+display(next),
      "The stationary store has received the next word. Its capacity stays fixed throughout the run.","Packet");
    note(at,-850,1,[0],"Panel",hit?"The spatial alarm matches":"No alarm pattern",
      "Compare a fixed horizontal word of 18,447 cells. The 18,080-tick test at site −850 starts here on empty.","Site −850");
    note(at+326,-850,1,[0],"Pulse",hit?"First expected high of this turn is absent":"High on time",
      "A low on this particular beat is enough if the phase is known. The full vertical word works at any phase.","Site −850");
    note(at+18079,-850,1,[0],"Window",hit?"The full vertical word matches":"Quiet",
      "All 18,080 readings come from the same physical cell. The receiver needs only this fixed test.","Site −850");
    current=next;
  }
  note(end,2547,1,[0],"End","Five turns on one orbit",
    "The display covers five steps. Lean covers the entire future of the two inputs. Storage remains bounded.","Second");
  return finish(sim,{...p,flip:false},events,{span:88,siteAxis:true,canFlip:false,
    comparison:trial?3*P+76353:76353,tagStation:{word,trial,turns,trace,matches}});
}

export function tagPanel(s){
  const {trial}=s.tagStation;
  const jump=trial?3*P:0;
  const pick=(word,l)=>`<button data-loop-input="${word}" data-loop-at="0" aria-pressed="${s.word===word}">${l}</button>`;
  return `<div class="choice-chart loopback-chart cadence-chart">
    <div class="row spread"><h3>Cyclic tag · 110, ε, ε</h3><span>${trial?"Diagnostic":"Ordinary orbit"}</span></div>
    <div class="row">${pick("10","10 · cycle")}${pick("00","00 · halt")}${pick("10/X","Flip generated head")}</div>
    <div class="four-register">${["Head","2","3","Tail"].map((x,i)=>
      `<div><span>${x}</span><b data-tag-slot="${i}"></b></div>`).join("")}</div>
    <small data-tag-explain></small>
    <div class="row"><span>Steps</span>${[0,1,2,3,4,5].map(k=>
      `<button data-pass="${k?k*P+37:0}">${k}</button>`).join("")}</div>
    <div class="reel-record">
      <div><h3>Last tape</h3><b data-tag-tape></b></div>
      <div><span>Program phase</span><b data-tag-phase></b></div>
      <div><span>Append</span><b data-tag-issue></b></div>
      <div><span>Return at site 0</span><b data-tag-return></b></div>
    </div>
    <div class="reel-record">
      <div><h3>Clock at −850</h3><b data-tag-signal></b></div>
      <div><span>First missed high</span><b data-tag-miss></b></div>
      <div><span>First full vertical word</span><b data-tag-word></b></div>
    </div>
    <div class="row">${[[1404,"Write"],[5525,"Return"],[3*P,"Generated head"],[76353+jump,"Pulse"],[94106+jump,"Vertical"]].map(([t,l])=>
      `<button data-pass="${t}">${l}</button>`).join("")}</div>
    <small>The two ordinary runs differ only at site 2571. A maximum of four tape bits can be present.</small>
  </div>`;
}

export function displayTag(panel,s,t){
  const {turns,trace,matches,trial}=s.tagStation;
  const set=(k,value)=>panel.querySelector("[data-tag-"+k+"]").textContent=value;
  const v=turns.findLast(a=>a.t<=t),hit=matches[0]??Infinity;
  const k=v.k,returned=k<5&&t>=k*P+5525;
  const moving=returned?k+1:k;
  const q=returned?v.next:v.tape;
  const pos=q&&moving>0&&moving<=3&&!(trial&&moving===3&&t>3*P)?3-moving:-1;
  for(const box of panel.querySelectorAll("[data-tag-slot]")){
    const i=+box.dataset.tagSlot;
    box.textContent=q[i]??"·";
    box.parentElement.classList.toggle("travel",i===pos);
  }
  set("explain",!q?"The tape is empty. The clock now reports the stop.":
    pos===0?"The highlighted one is back at the head. It can append again.":
    pos>0?"Follow the highlighted one from the first 110 append.":
    trial&&k>=3?"Only the returning contact was changed.":"Remove one bit. A one in phase zero appends 110.");
  set("tape",v.tape||"ε");
  set("phase",v.tape?String(v.phase):"Stopped");
  set("issue",v.tape?v.append||"ε":"—");
  set("return",returned?v.next||"ε":k===5?"End":"Waiting");
  set("signal",trace.slice(Math.max(0,t-12),t+1));
  set("miss",t>=hit+326?"Tick "+(hit+326):"None so far");
  set("word",t>=hit+18079?"Tick "+(hit+18079):"Quiet");
}
