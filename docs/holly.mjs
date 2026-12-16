import {holly as code} from "./holly-data.mjs";
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const {rules,words,period,packets,delay}=code;
export const unpack=(base64,length)=>[...atob(base64)].map(x=>[...x.charCodeAt(0).toString(2).padStart(8,"0")].reverse().join("")).join("").slice(0,length);
const end=delay+rules.length*period;
let program;
const pattern=unpack(code.pattern,18447);
const vertical=Array.from({length:18080},(_,t)=>t===326?"0":code.rhythm[(13+10*t)%101]).join("");
export const hollySeed=word=>row((program??=unpack(code.program,72-code.start))+packets[words.indexOf(word)],code.start);

function digits(sim,t){
  return String(sim.cell(t,4))+sim.cell(t,6)+sim.cell(t,7);
}
const tape=raw=>words[code.encode.indexOf(parseInt(raw,2))];
const name=w=>w||"ε";
const turnTime=k=>delay+k*period;

// Read the sensor independently of the logical command dates. The word
// starts at the returned tick. Its last sample is 18,079 ticks later.
function search(trace){
  const hits=[];
  for(let t=trace.indexOf(vertical);t>=0;t=trace.indexOf(vertical,t+1))hits.push(t);
  return hits;
}

export function hollyRun(p){
  const input=p.word==="-"?"":p.word;
  if(!words.includes(input))throw Error("Use 1, 01, 11, 001, 011, 101, 111 or − for empty.");
  const sim=packedOrbit(hollySeed(input),end,-19469,6150,undefined,-850);
  const trace=sim.trace.join(""),hits=search(trace);
  const turns=[],events=[],anchors=[];
  const start=point(sim,0,72,7,[0,1,6],"Input","Three independent input cells",
    "Only sites 72, 73 and 78 depend on the input. Twelve identical transfers load the three-bit register in 156 ticks.","72, 73, 78");
  check(start.value===input.padEnd(3,"0"));
  events.push(start);
  let expected=input;
  for(let k=0;k<=rules.length;k++){
    const t=turnTime(k),raw=digits(sim,t),word=tape(raw);
    const rule=rules[k],final=k===rules.length;
    const issued=word[0]==="1",next=final?null:word.slice(1)+(issued?rule:"");
    check(word===expected);
    const action=final?"End of replay":!word?"Empty":!issued?"Skip":rule?"Append "+rule:"Drop";
    const title="Tape "+name(word)+(final?"":" · "+action.toLowerCase());
    const why=final?"The same three sites now hold the result after six turns.":
      !word?"The tape stays empty. Follow the three neighboring cells at the sensor.":
      "Rule "+name(rule)+". "+(issued?"The head is a one, so the rule is applied. ":"The head is a zero, so the rule is skipped. ")+
      "After the pop the next tape is "+name(next)+".";
    turns.push({t,k,raw,word,rule,next,action});
    events.push(point(sim,t,4,4,[0,2,3],String(k),title,why,"4, 6, 7"));
    if(final)break;
    expected=next;
    const same=sim.read(t+965,-18929,18447)===pattern;
    check(same===!word);
    if(same)anchors.push(t+965);
    events.push(point(sim,t+965,-850,1,[0],"Word",same?"Empty-tape word present":"The spatial word is absent",
      "Compare the 18,447 cells from −18,929 through −483 with one fixed pattern. The grid shows the part near the listening site.","Site −850"));
    const gate=sim.read(t+1290,-851,3);
    turns[k].gate=gate;
    check(gate===(word?"100":"101"));
    events.push(point(sim,t+1290,-851,3,[0,1,2],"Gate","The three inputs to site −850",
      word?"The neighbors read 100. The left one produces the expected high.":"The neighbors read 101. Both sides are high, so the next value at −850 is zero.","Rule 30"));
    check(sim.cell(t+1291,-850)===Number(!!word));
    events.push(point(sim,t+1291,-850,1,[0],"Beat",word?"Expected high":"Missing high",
      "A single low needs phase information. Continue to see whether the entire vertical word occurs.","Site −850"));
    const found=hits.includes(t+965);
    events.push(point(sim,t+19044,-850,1,[0],"Scan",found?"Full vertical word":"Vertical test quiet",
      found?"This tick completes the 18,080 consecutive samples at −850. A detector can recognize the word without counting commands.":
        "The expected high prevents the vertical pattern from forming.","Final sample"));
    events.push(point(sim,t+59241,4752,8,[4,6,7],"Return","The returning packet",
      "The packet is 4,752 sites east of its destination. The remaining 10,296 ticks apply the selected map and return the result to the same three sites.","Packet pins"));
  }
  check(anchors.join()===hits.join());
  return finish(sim,{...p,flip:false},events,{span:84,siteAxis:true,canFlip:false,
    comparison:hits.length?hits[0]+326:1291,holly:{input,turns,hits,trace}});
}

export function hollyPanel(s){
  const {input,turns}=s.holly;
  const words=["","1","01","11","001","011","101","111"];
  return `<div class="choice-chart loopback-chart">
    <div class="row spread"><h3>Three-bit register · six rules</h3><span data-six-time></span></div>
    <div class="row"><span>Input</span>${words.map(w=>`<button data-loop-input="${w||"-"}" data-loop-at="0" aria-pressed="${w===input}">${name(w)}</button>`).join("")}</div>
    <div class="row"><span>Turns</span><button data-pass="0">Load</button>${turns.map(({t,k,rule})=>`<button data-pass="${t}">${rule===undefined?"Result":(k+1)+" · "+name(rule)}</button>`).join("")}</div>
    <div class="reel-pair">
      <div class="reel-record">
        <div><h3>Last read</h3><b data-six-tick></b></div>
        <div><span>Sites 4, 6, 7</span><b data-six-bits></b></div>
        <div><span>Tape</span><b data-six-tape></b></div>
        <div><span>Action</span><b data-six-act></b></div>
        <div><span>Tapes so far</span><b data-six-past></b></div>
      </div>
      <div class="reel-record">
        <div><h3>Site −850</h3><b data-six-status></b></div>
        <div><span>Last 13 ticks</span><b data-six-column></b></div>
        <div><span>At the gate</span><b data-six-gate></b></div>
        <div><span>First spatial match</span><b data-six-start></b></div>
        <div><span>First vertical match</span><b data-six-word></b></div>
      </div>
    </div>
    <div class="row"><span>This turn</span>${[[965,"Pattern"],[1290,"Gate"],[1291,"Beat"],[19044,"Full scan"],[59241,"Return"]].map(([dt,label])=>`<button data-pass="${dt}" data-six-offset="${dt}">${label}</button>`).join("")}</div>
    <small>Change the input to compare the same tick. Try 101 and 111 on the fourth turn. The sensor scans every tick. This finite patch runs one complete six-rule pass.</small>
  </div>`;
}

export function displayHolly(panel,s,t){
  const {turns,hits,trace}=s.holly;
  const turn=turns[Math.max(0,Math.floor((t-delay)/period))],{k,word,raw,action}=turn;
  const dt=t-turn.t,anchor=hits[0]??Infinity,done=k===rules.length;
  const put=(i,v)=>panel.querySelector("[data-six-"+i+"]").textContent=v;
  put("time",dt<0?"Loading · "+(delay-t)+" ticks left":done?"End of pass":"Turn "+(k+1)+" · +"+dt);
  put("tick",dt<0?"Loading":"Tick "+turn.t);put("bits",dt<0?"—":raw);put("tape",name(word));put("act",dt<0?"Load":action);
  put("past",turns.slice(0,k+1).map(r=>name(r.word)).join(" → "));
  put("column",trace.slice(Math.max(t-12,0),t+1).padStart(13,"·"));
  put("status",dt<1291?"Listening":trace[turn.t+1291]==="0"?"Missing high":"In phase");
  put("gate",dt<1290?"—":turn.gate);
  put("start",t<anchor?"Quiet":"Tick "+anchor);
  put("word",t<anchor+18079?"Quiet":"Tick "+(anchor+18079));
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]")){
    if(b.dataset.sixOffset)b.dataset.pass=turnTime(Math.min(k,5))+Number(b.dataset.sixOffset);
    b.setAttribute("aria-pressed",String(+b.dataset.pass===(b.dataset.sixOffset?t:dt<0?0:turn.t)));
  }
}
