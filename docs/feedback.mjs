import {queue, branches} from "./queue.mjs";
import {$, $$, icon, Player, stage, controls, reduceMotion} from "./player.mjs";
import {proof, queueRevision} from "./research.mjs";

const copies=["Ordinary run","Flip the write","Flip the head","Flip both"];
const source="https://github.com/skryl/rule30/blob/"+queueRevision+"/FEEDBACK.md";
const split = word => word[0]+" | "+word.slice(1);
const option = (value,label,active) => `<option value="${value}" ${active?"selected":""}>${label}</option>`;
const choice = (id,label,options) => `<label class="preset"><span>${label}</span><select id="${id}" aria-label="${label}">${options}</select>${icon("down",14)}</label>`;
const jump = (s,k,label) => `<button class="jump" data-sample="${k}"><span>${label}</span><b>t ${s.checkpoints[k]}</b>${icon("right",15)}</button>`;
const rows = s => s.events.map(({step,tick,expected,observed,flip_site})=>
  `<tr data-event="${step}" class="${step>s.p.steps?"beyond":""}">
    <td><button data-sample="${step}" aria-label="Jump to tick ${tick}">${tick} ↗</button></td>
    <td>${split(expected)}</td><td>${split(observed)}</td>
    <td>${observed===expected?"✓":"≠"}${flip_site===null?"":" · flip "+flip_site}${step>s.p.steps?" extra":""}</td></tr>`).join("");

function lesson(s) {
  const {p,sites,separation,horizon}=s;
  const [name,line,causal]=({2:["two",260,277],3:["three",264,286],4:["four",325,329]})[p.n];
  return `<div class="columns">
    <section class="card returning"><h2>Follow a bit around the queue</h2>
    <p>The purple cell stores the register. Take the first green bit as the new register, shift the queue and write NAND of the old register and head into the last slot. One update takes ${p.stride} ticks.</p>
    <div class="jumps">${jump(s,1,"First write")}${jump(s,p.n,"Read it back")}${jump(s,p.n+1,"Next write")}</div>
    <details open><summary>Did the first write matter?</summary>
    <p>Start with all ones. Run an ordinary copy and then flip the cell at site ${sites.at(-1)} just after tick ${p.stride}. The head at tick ${p.stride*p.n} changes from 0 to 1. That changes the next write from 1 to 0. Flip the head too and the next write returns to 1.</p>
    <p>Flips are controlled interventions on separate copies. The ordinary run evolves by Rule 30 alone.</p>
    <a class="source" href="#circuits?n=${p.n}&amp;t=${p.stride*(p.n+1)}">Compare at the next write →</a></details>
    <details><summary>Where are the bits?</summary>
    <p>Read physical sites ${sites.join(", ")} on every multiple of ${p.stride}. ${separation?
      "XOR each bit with the cell "+separation+" sites to the right. At tick zero a copy of each input sits one site after the corresponding second probe. The two strips share a row and their cones stay separate through this test.":
      "Each value comes straight from one cell. Only these initial sites vary with the input."}</p>
    <p>The initial template starts at site −${horizon}. Outside the finite patch all cells are zero. The display records the value before any requested flip. Select a cell to see how its three parents produced it.</p>
    <a class="source" href="./queues.json">Initial templates →</a></details>
    <details><summary>Math and Lean proofs</summary>
    <p>Write the state as r | aw, where a is the head and w is the rest. The reference update sends it to a | w·¬(r ∧ a). With an all-ones queue and flip flags u and v, the three highlighted samples are ¬r, (¬r) ⊕ u and r ⊕ u ⊕ v.</p>
    <p>Lean proves this response, checks all ${2<<p.n} ordinary inputs through tick ${horizon}, and proves failure for the all-zero input at the next checkpoint. ${separation?"The three highlighted bits also hold on the first strip alone for the all-ones queue.":""}</p>
    ${proof("FixedQueue","FixedQueue."+name+"_orbit",queueRevision,line)}
    ${proof("FixedQueue","FixedQueue.causal_"+name,queueRevision,causal)}
    ${separation?proof("FixedQueue","FixedQueue.primary_response",queueRevision,343):""}
    <a class="source" href="${source}">How the search works →</a></details></section>
    <section class="card samples"><div class="row spread"><h2>Checkpoint log</h2><span class="light">R | Queue</span></div>
    <p>Compare the reference queue to the sampled cells. The last row goes one update past the verified limit.</p>
    <table><thead><tr><th>Tick</th><th>Expected</th><th>Read</th><th>Result</th></tr></thead><tbody>${rows(s)}</tbody></table></section>
  </div>
  <div class="next"><div><h2>Why only three rotations?</h2><p>The search chose a single template for all inputs of this size. It fitted the desired truth tables for a fixed number of steps. Keeping the same row and continuing already fails on ${({2:"7 of 8",3:"15 of 16",4:"32 of 32"})[p.n]} ordinary inputs. Reusing one design indefinitely remains open.</p></div>
  <a class="outline" href="#proof">Explore universality ${icon("arrow")}</a></div>`;
}

function display(s,t) {
  const {p,events,strip,separation}=s;
  const k=Math.floor(t/p.stride), e=events[k];
  const limit=t>s.horizon;
  $("#queue-phase").textContent=limit?"Past the limit":`Update ${k} / ${p.steps}`;
  $("#queue-phase").classList.toggle("past",limit);
  $("#sample-time").textContent="t "+e.tick;
  if(display.last===e && display.strip===strip) return;
  display.last=e; display.strip=strip;
  $("#read-sites").textContent=s.sites.map(j=>j+strip*separation).join(" · ");
  $("#observed").innerHTML=[...e.observed].map((bit,j)=>`<span class="${!j?"r-cell":""} ${j===p.n&&k?"written":""}"><b>${bit}</b><small>${!j?"Reg":j===1?"Head":j===p.n?"Tail":"Q"+j}</small></span>`).join("");
  $("#read-raw").textContent=separation?e.raw+" ⊕ "+e.second+" = "+e.observed:"Direct read · "+e.raw;
  const same=e.observed===e.expected;
  $("#queue-match").textContent=(same?"✓ Matches ":"≠ Expected ")+split(e.expected);
  $("#queue-match").classList.toggle("past",!same);
  const post=[...e.observed];
  if(e.flip_site!==null)post[e.flip_site/p.gap]^=1;
  $("#next-gate").textContent=k>p.steps?"Extra sample":`${post[0]} NAND ${post[1]} → ${1-(post[0]&post[1])}`;
  $("#queue-hint").textContent=k>p.steps?(same?"This input still agrees. Try all zeros to see a failure.":"The continuation disagrees with the queue."):
    e.flip_site!==null?`After the sample, flip site ${e.flip_site}. The next update uses the changed bit.`:
    k===p.steps?"Verified through here. The next sample tests the limit.":
    k===p.n?"The first write is back at the head. Now it is an operand.":
    k===p.n+1?"The new tail uses the returning bit.":
    k===1?"The first result is in the tail. Watch it move toward the head.":
    "The head becomes the register. The new result goes to the tail.";
  for (const tr of $$("[data-event]"))tr.classList.toggle("active",+tr.dataset.event===k);
  for (const btn of $$(".jump"))btn.classList.toggle("active",+btn.dataset.sample===k);
}

export function feedback({main,templates,params,go,share,navTo,shareButton,intro}) {
  const p=templates.find(p=>p.n===Number(params.get("n")))??templates[0];
  const input=branches(p,params.get("bits")??"").length?params.get("bits"):"1".repeat(p.n+1);
  const allowed=branches(p,input);
  const flags=allowed.find(f=>f===Number(params.get("flip")))??0;
  const s=queue(p,input,flags);
  s.strip=Number(!!s.separation&&params.get("strip")==="1");
  const words=Array.from({length:2<<p.n},(_,i)=>i.toString(2).padStart(p.n+1,"0"));
  main.innerHTML=intro("Circuits","In the NAND queue, a result returns to the head and changes a later write.",shareButton)+
    `<section class="bench queue" aria-label="Fixed-site queue simulation">
    <div class="bar">
    ${choice("size","Queue",templates.map(q=>option(q.n,q.n+" bits",q===p)).join(""))}
    ${choice("initial","Input",words.map(w=>option(w,split(w),w===input)).join(""))}
    ${choice("copy","Run",allowed.map(f=>option(f,copies[f],f===flags)).join(""))}
    ${s.separation?choice("strip","View",["Strip 1","Strip 2"].map((name,i)=>option(i,name,i===s.strip)).join("")):""}
    <button class="outline" id="limit">Test the limit ${icon("arrow",15)}</button>
    </div>
    <div class="workspace">${stage("Register","Queue",false)}
    <aside class="monitor">
    <div class="sampled"><div class="row spread"><h3 id="queue-phase"></h3><span class="minor" id="sample-time"></span></div>
    <div id="observed"></div><div id="read-raw" class="minor"></div><div id="queue-match" class="mono"></div></div>
    <div class="lesson"><h3>Next tail bit</h3><div id="next-gate" class="formula"></div><p id="queue-hint"></p></div>
    <div class="sites"><h3>${s.separation?"Paired XOR · ":""}Fixed sites</h3><span id="read-sites" class="mono"></span></div>
    </aside></div>${controls("checkpoint")}</section>
    <p class="q-caption">${flags?"Diagnostic copy · "+copies[flags]+". Samples come before flips.":"One orbit · No interventions."} ${allowed.length<4?'Choose an all-ones queue to compare both flips.':"Switch runs to compare the same checkpoint."} Verified through tick ${s.horizon}.</p>`+lesson(s);
  const player=new Player(s,display,p.stride/2.25);
  const link=(bits=input,flip=flags,t=player.tick)=>navTo("circuits",{n:p.n,bits,flip,strip:s.strip,t});
  $("#size").onchange=e=>go(navTo("circuits",{n:e.target.value}));
  $("#initial").onchange=e=>go(link(e.target.value,0,0));
  $("#copy").onchange=e=>go(link(input,+e.target.value));
  if(s.separation)$("#strip").onchange=e=>{
    s.strip=Number(e.target.value);
    player.hideInfo();
    display(s,player.tick);
  };
  $("#share").onclick=()=>share(link());
  $("#limit").onclick=()=>go(link("0".repeat(p.n+1),0,s.end));
  for(const b of $$("[data-sample]")) b.onclick=()=>{
    player.seek(s.checkpoints[+b.dataset.sample]);
    if($(".queue").getBoundingClientRect().top<0)$(".queue").scrollIntoView({block:"start"});
  };
  if(params.has("t"))player.seek(+params.get("t")||0);else if(!reduceMotion.matches)player.play();
  return player;
}
