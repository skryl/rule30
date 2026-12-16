// Four nonadjacent queue taps on the Canal wall. Only the moving
// guide uses a launch age. The stationary column runs from tick zero.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {lesson,little,taps} from "./halt.mjs";
import {portColumn,trials,west} from "./halt-port.mjs";

const seedBits=0x1af8786329cn,mark="0110";
const rays=[31,30,28,25];
const extra=["ZERO","RULE","H1","H2"];
const safe=new Set([36, 60, 92, 164, 220, 316, 348, 420, 448, 476, 572, 604, 612, 676, 704, 732, 828, 860, 988, 1084, 1116, 1124, 1188, 1244, 1260, 1340, 1372, 1472, 1500, 1532, 1596, 1628, 1636, 1700, 1728, 1756, 1852, 1884, 1956, 2012]);

function probe(sim,t){
  return rays.map(r=>sim.cell(t,t+r)).join("");
}

export function flagClock(p){
  const {word}=p,four=/^[01]{4}$/.test(word);
  if(!four&&!extra.includes(word))throw Error("Use four bits, ZERO, RULE, H1 or H2.");
  const pin=word==="ZERO"?33:word==="RULE"?40:null;
  const x=pin?seedBits^(1n<<BigInt(pin-1)):seedBits;
  const seed=row(little(x,41),1,west),end=1352;
  const sites=four?rays.flatMap((r,i)=>word[i]===mark[i]?[]:[170+r]):[];
  const later=word==="H1"?212:word==="H2"?210:null;
  const changes=sites.length?new Map([[170,sites]]):later?new Map([[182,later]]):null;
  const sim=packedOrbit(seed,end,-540,1500,changes);
  const column=portColumn(sim),{first}=column;
  const reads=trials(sim),last=reads.at(-1),target=1169;
  check(first===(last.stay?null:last.t+8)&&first===(word===mark?target:null));
  let lock=null;
  for(let t=0;t<=end;t+=13){
    const field=sim.read(t,1,11);
    if(safe.has(parseInt([...field].reverse().join(""),2))){
      lock=t;
      break;
    }
  }
  check(first===null?lock!==null:lock===null||lock>first);
  const packet=sim.read(target-1,1,16);
  if(first)check(packet===little(0xadbn,16));
  const before=probe(sim,170);
  check(before===(word==="ZERO"?"1011":mark));
  if(later)check(sim.cell(182,later)===1);
  const events=[];
  const put=(t,x,n,id,label,info,role,indices=taps(n))=>
    events.push(point(sim,t,x,n,indices,id,label,info,role));

  put(0,33,10,"Start",pin?"Change one cell before launch":"One input bit and one rule",
    pin?"Only site "+pin+" differs from the main run. After initialization all cells evolve on their own.":
    "Site 33 holds the input one. Sites 39–42 hold the word to append. Only the diagnostic copies change a cell later.","Input and rule",[0,6,7,8,9]);
  put(2,41,4,"Rule","The program moves two cells east",
    "This word is the rule in the header. The queue will carry the output in a different set of cells.","Program");
  put(112,137,7,"Early","An earlier reading of the same four rays",
    "The moving taps now read "+probe(sim,112)+". On both inputs 0 and 1 they read 0110 here. A scan for those digits alone would give a false positive.","Moving taps",[6,5,3,0]);
  put(170,195,7,"Write",pin?"Compare the four sites":"The queue has written 0110",
    pin?(pin===40?"The same sites still read 0110. Changing the rule changed their surroundings, so no alarm follows.":
      "The original input bit is low. The receiver has already entered a repeating quiet state."):
      "Read sites 201, 200, 198 and 195 in tape order. "+
      (sites.length?"This copy now replaces 0110 with "+word+". Only the changed cells are flipped.":"All four cells have evolved by Rule 30 since startup."),
    "Four taps",[6,5,3,0]);
  if(!pin&&!sites.length)put(182,207,6,"Head","A new one reaches the head",
    "The opening zero has left. The tape reads 110."+
      (later?" This copy now changes the high at site "+later+".":" The two high cells can each prevent the later signal if changed."),
    "Generated bits",[5,3,0]);
  if(first!==null){
    put(last.t,4,5,"Send","The 89th trial sends a signal",
      "The receiver has returned to the same entrance 88 times. These five cells now interrupt the cycle.","Sites 4–8");
    put(first-1,1,16,"Arrive","A packet reaches the receiver",
      "Sixteen consecutive cells match the traveling packet. The next tick will change the stationary oscillator.","Sites 1–16");
  }else{
    put(lock,1,11,"Lock","All future cycles stay quiet",
      "These eleven cells belong to a closed set. Every possible continuation returns to that set after thirteen ticks without a clock error.","Quiet state");
  }
  put(target,-3,4,"Check",first?"First missing high":"The expected high arrives",
    first?"Read 0010 from left to right and 000 down site 0. Each test succeeds here for the first time.":
      "The unedited input 1 gives 0010 here. This copy reads 0011 and its oscillator stays in phase.","Sites −3 to 0");
  put(end,0,1,"End",first?"A break is on record":"The oscillator keeps running",
    first?"The first break was at tick 1,169. Only the history of site 0 is needed to recognize it.":
    "The receiver entered its quiet set at tick "+lock+". There is no later missing high.","Site 0");
  const flag={sites,later,pin,before,lock:first?null:lock};
  const signal={column,first,receiver:{reads,target,flag},compareAt:target};
  const view=lesson(sim,p,events,null,"Write a four-bit signal",
    "Only the guide follows moving taps. The clock test listens to site 0 at every tick.",signal);
  view.siteAxis=true;
  const regions=view.regions;
  view.regions=t=>[[0,1,"pulse"],...regions(t)];
  return view;
}

export function flagChart(s){
  const {word}=s,{sites,pin,later}=s.signal.receiver.flag;
  const alt=sites.length?word:mark;
  const select=(val,label)=>`<button data-flag-choice="${val}" aria-pressed="${val===word}">${label}</button>`;
  const squares=rays.map((r,j)=>{
    const val=alt.slice(0,j)+String(1-Number(alt[j]))+alt.slice(j+1);
    return `<button data-flag-choice="${val}" data-flag-bit="${j}" aria-pressed="${alt[j]!==mark[j]}"
      aria-label="Toggle site ${170+r}, currently ${alt[j]}"><span>Site ${170+r}</span><b>${alt[j]}</b></button>`;
  }).join("");
  return `<div class="choice-chart flag-chart">
    <div class="row spread"><h3>From write to clock</h3><button data-pass="1169">Compare · 1169</button></div>
    <div class="row">${select(mark,"Original")}${select("ZERO","Input 0")}${select("RULE","Rule bit off")}</div>
    <div class="direct-guide">
      <div class="row spread"><span>Moving taps · live</span><b data-flag-live></b></div>
      <p data-flag-note></p>
    </div>
    <div class="row spread"><strong>Change the write</strong><button data-pass="170">See tick 170</button></div>
    <div class="flag-grid">${squares}</div>
    <small>${pin?"Choose a bit to start a diagnostic copy of the original run.":later?"The write is intact. The edit comes twelve ticks later.":
      sites.length?"After sampling at tick 170, replace 0110 with "+word+". All initial cells stay the same.":
      "Rule 30 writes all four bits. Toggle any combination to test a separate copy."}</small>
    <div class="row"><span>Flip at 182</span>${select("H1","Site 212")}${select("H2","Site 210")}</div>
  </div>`;
}

export function displayFlag(panel,s,t){
  const {sites,later,pin,lock}=s.signal.receiver.flag;
  panel.querySelector("[data-flag-live]").textContent=probe(s,t);
  panel.querySelector("[data-flag-note]").textContent=
    lock!==null&&t>=lock?"Quiet from tick "+lock+". The receiver is in a closed set.":
    t>=1169?"The clock missed its high at 1169.":
    t>=1161&&s.signal.first?"The five receiver cells have sent the signal.":
    t<170?"Read sites "+rays.map(r=>r+t).join(", ")+". These four digits can also appear between commands.":
    pin===40?"Same four bits at 170. Changing the rule kept the clock quiet.":
    sites.length?"At 170, read 0110, then substitute "+s.word+" before the next tick.":
    later&&t>=182?"The generated one at site "+later+" is inverted after sample 182.":
    t===170?"These four taps hold the generated word in tape order.":
    "Write complete. Keep watching site 0 for three consecutive lows.";
}
