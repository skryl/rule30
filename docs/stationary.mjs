// One initial word, one ordinary Rule 30 trajectory. The lookup table
// selects the seed. All measurements come from the computed orbit.
import {scannerInputs} from "./scanner-inputs.mjs";
import {compassScannerSeed} from "./compass_scanner.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const period=2634;
const digits=n=>Array.from({length:n},(_,i)=>i);

function configure(p){
  if(p.mode==="scanner"){
    if(!/^[01]{1,12}$/.test(p.word))throw Error("Enter 1–12 bits, with the earliest result first.");
    const n=p.word.length,size=2**(12-n),offset=parseInt(p.word,2)*size;
    return {value:Math.min(...scannerInputs.slice(offset,offset+size)),n,goal:p.word};
  }
  const m=/^(\d{1,6})\/([2-9]|1[0-2])$/.exec(p.word);
  if(!m||+m[1]>262143)throw Error("Use an input from 0 to 262143 and 2–12 passes. Try 0/3.");
  return {value:+m[1],n:+m[2],goal:""};
}

export function stationary(p){
  const {value,n,goal}=configure(p),seed=compassScannerSeed(value,n);
  const edit=[953,296],end=n*period;
  const sim=packedOrbit(seed,end,-2352,610,p.flip?new Map([edit]):undefined);
  const size=Math.max(1,value.toString(2).length);
  const first=point(sim,0,202,size,digits(size),"In","Start at site 202",
    `The input is ${value}. Its low bit comes first on the row. ${goal?"The target chose this input. All further bits come from Rule 30.":"The same controller runs for every input."}`,"Input");
  check(parseInt([...first.raw].reverse().join(""),2)===value);
  first.value=String(value);
  const events=[first],passes=[];
  const phase=sim.read(953,-2352,2648);
  for(let i=0;i<n;i++){
    const t=i*period,tag=String(i+1);
    const a=point(sim,t+950,297,3,[0,1,2],"A"+tag,"Read three operands",
      "The counter has moved past its starting position. Sites 297, 298 and 299 hold the three inputs A, B and C.","A · B · C");
    const [x,y,z]=Array.from(a.raw,Number);
    const and=point(sim,t+952,295,3,[0,1,2],"G"+tag,"Two cells prepare the gate",
      `At the right, A AND (B OR C) is ${x&(y|z)}. The 1 and 0 to its left will complement it on the next tick.`,"Gate");
    const change=p.flip&&i===0;
    const b=point(sim,t+953,296,1,[0],"B"+tag,"Read the result at site 296",
      change?"The diagnostic copy flips just this cell after the reading. The stored value goes to the counter.":
      "This bit is the complement of A AND (B OR C). A one completes the fixed detector pattern. A zero leaves it silent.","Result");
    const stored=Number(b.raw)^Number(change);
    check(and.raw==="10"+(x&(y|z))&&Number(b.raw)===1-(x&(y|z)));
    check(sim.read(b.tick,-2352,2648)===phase);
    if(goal)check(b.raw===goal[i]);
    const count=point(sim,t+1791,150,1,[0],"C"+tag,"Load the result",
      `The marker moves ${stored?"right":"left"} with count ${stored}. Site 150 tests for zero. A one here means the count is zero.`,"Zero flag");
    const reset=point(sim,t+1796,149,1,[0],"R"+tag,"Restore a count of one",
      "A NAND gate with a zero input gives one on either path. The data to the right continue evolving.","Reset");
    const back=point(sim,t+period,197,5,digits(5),"↺"+tag,"The counter returns",
      `The pattern 10001 is back at the same five sites. ${i===n-1?"The scanner continues beyond this display.":"The next pass will read the changing word at the same three sites."}`,"Marker");
    check(Number(count.raw)===1-stored&&reset.raw==="1"&&back.raw==="10001");
    events.push(a,and,b,count,reset,back);
    passes.push({t,raw:a.raw,out:b.raw,stored,count:1-Number(count.raw)});
  }
  return finish(sim,p,events,{span:106,edit,comparison:3587,scanner:{value,n,goal,passes}});
}

export function scannerPanel(s){
  const {value,n,passes,goal}=s.scanner;
  const label=(text,contents)=>`<div class="scan-track"><b>${text}</b><div>${contents}</div></div>`;
  const outputs=(key,when,title)=>passes.map(({t},i)=>
    `<button data-pass="${t+when}" data-sample="${key}" data-i="${i}" aria-label="Pass ${i+1}, ${title}, tick ${t+when}" title="${title} · tick ${t+when}">·</button>`).join("");
  const toggles=[...goal].map((b,i)=>
    `<button data-goal="${i}" aria-label="Toggle requested bit ${i+1}" aria-pressed="${b==="1"}">${b}</button>`).join("");
  return `<div class="row spread"><h3>Input <b>${value}</b></h3><span class="scan-status"></span></div>
    <div class="scan-rack" style="--passes:${n}">
      ${goal?label("Target",toggles):""}
      ${label("Read",outputs("out",953,"Output bit"))}
      ${label("Count",outputs("count",1791,"Loaded count"))}
    </div>
    <small>${goal?"Toggle a target bit to find a new input. ":s.flip?"The first result changes after the read. ":""}Select a reading or count to inspect its cells.</small>`;
}

export function updateScanner(panel,s,t){
  const {n,passes}=s.scanner;
  const i=Math.min(n-1,Math.floor(t/period));
  panel.querySelector(".scan-status").textContent=`Pass ${i+1} of ${n}`;
  for(const b of panel.querySelectorAll("[data-sample]")){
    const k=+b.dataset.i,visible=t>=+b.dataset.pass;
    b.textContent=visible?passes[k][b.dataset.sample]:"·";
    b.setAttribute("aria-current",i===k&&visible?"step":"false");
    b.classList.toggle("lit",visible&&b.textContent==="1");
  }
}
