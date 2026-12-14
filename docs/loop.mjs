import {loop} from "./loop-engine.mjs";
import {$, $$, icon, Player, stage, controls, reduceMotion, clamp} from "./player.mjs";
import {proof, loopRevision} from "./research.mjs";

const limit=256;
const theorem=(name,line)=>proof("Loop","Loop."+name,loopRevision,line);
const inputNames=["R","C","D"];
const phases={NAND:"NAND",select:"Select",write:"Write",reread:"Read back",store:"Store"};
const number=n=>String(n).replace("-","−");
const jump=(t,text)=>`<button class="jump" data-loop-tick="${t}"><span>${text}</span><b>t ${t}</b>${icon("right",15)}</button>`;

function setup(s) {
  const tails=new Set(["0","1","01","1011","1100101",s.right]);
  const inputButtons=inputNames.map((name,i)=>`<button class="bit"
    id="loop-${name.toLowerCase()}" aria-pressed="${s.bits[i]==="1"}" aria-label="Toggle input ${name}">${name}<b>${s.bits[i]}</b></button>`).join("");
  return `<div class="bar">
    <div class="row loop-inputs"><span>Input</span>${inputButtons}</div>
    <label class="preset"><span>Right tail</span><select id="loop-right" aria-label="Right tail">${[...tails].map(tail=>
      `<option value="${tail}" ${tail===s.right?"selected":""}>${tail}…</option>`).join("")}</select>${icon("down",14)}</label>
    <div class="row loop-length"><span id="loop-length"></span><button class="outline" id="loop-extend">${icon("plus",15)}Extend run</button></div>
    </div>`;
}

// Four samples, three physical site columns. A muted bit comes from a real
// neighboring cell in that row. Only one location is read at each tick.
function monitor() {
  return `<aside class="monitor">
    <div class="loop-live">
      <div class="row spread"><h3 id="loop-phase"></h3><span id="loop-location" class="minor"></span></div>
      <div class="row"><strong id="loop-value"></strong><p id="loop-note"></p></div>
    </div>
    <div class="loop-path">
      <div class="row spread"><h3 id="loop-round"></h3><span class="minor">Physical sites</span></div>
      <div id="loop-route">
        <div class="loop-line minor"><span>Tick</span><span>Action</span><span></span><span></span><span></span></div>
        ${["Start","Write","Read","Store"].map((label,i)=>
          `<button class="loop-line" data-loop-point="${i}"><span></span><span>${label}</span><b></b><b></b><b></b></button>`).join("")}
      </div>
    </div>
    <div class="loop-control"><button class="outline" id="loop-flip" aria-pressed="false"></button>
    <span id="loop-mode" class="minor"></span></div>
  </aside>`;
}

function lessons() {
  return `<div class="columns loop-lessons">
    <section class="card">
      <h2>Which bit goes into the loop?</h2>
      <p>R is the current bit, D is new data and C chooses between them. Switch C or change the right tail above, then jump to a sample.</p>
      <div class="jumps">${jump(0,"Set up the five cells")}${jump(3,"Compute NAND")}${jump(6,"Select a bit")}</div>
      <p>The input is <code>01RCD</code> at sites −2 through 2. To its left, <code>11100</code> repeats. Everything to the right can vary freely.</p>
      <details><summary>How the selector works</summary>
        <p>At tick 3, site −1 holds <code>¬(R ∧ (C ∨ D))</code>. Three ticks later, site −2 holds <code>C ? R : D</code>. A 1 just to its right makes the next round repeatable. Only one selected bit survives in the loop.</p>
        ${theorem("Prefix.nand",107)}${theorem("load",120)}${theorem("selector",259)}
      </details>
    </section>
    <section class="card">
      <h2>Did the write matter?</h2>
      <p>Follow the first round. It writes the opposite value one cell right, reads its inverse back at the starting site, then stores the written value one cell left.</p>
      <div class="jumps">${jump(7,"Write to site −1")}${jump(8,"Read back at site −2")}${jump(9,"Store at site −3")}</div>
      <p>Choose <b>Flip write</b> to test a separate copy. Changing the cell just after its sample reverses the next read and every later stored value. Return to the ordinary run to compare.</p>
      <details><summary>What Lean proves about feedback</summary>
        <p>Replacing the write with a value v gives exactly the row that would follow from starting that round with ¬v. After the next two ticks, the stored bit is v and the required surrounding cells are ready for another round. The ordinary run has no interventions.</p>
        ${theorem("Ready.change_write",207)}${theorem("Ready.response",225)}
      </details>
    </section>
  </div>
  <section class="card deep loop-proof"><h2>How far does this go?</h2>
    <p>The same five-cell patch works for every round. The loop can retain one bit indefinitely. It repeats a fixed update and cannot hold an expanding tape. The longer <a href="#circuits">NAND queues</a> use a separate construction with a finite time limit.</p>
    <details><summary>The repeating pattern and its Lean proof</summary>
      <p>Start a round at tick <code>6 + 3k</code> and site <code>j = −2 − k</code> with value b. The next three samples at j + 1, j and j − 1 are ¬b, b and ¬b. The cells to the left regenerate their original pattern shifted by one. Induction gives the original selection at every tick <code>6 + 6k</code> at site <code>−2 − 2k</code>, for every nonnegative integer k.</p>
      <p>The simulator renders up to ${limit} rounds at a time. Extending a run recomputes a larger portion of the same orbit.</p>
      ${theorem("Prefix.next",68)}${theorem("cycle",157)}${theorem("round",173)}${theorem("retained",188)}
    </details>
  </section>`;
}

function roundAt(s,t) {
  return clamp(Math.floor((t-7)/3),0,s.rounds-1);
}

function drawRound(s,t,k) {
  const base=6+3*k, j=-2-k;
  $("#loop-round").textContent="Round "+(k+1);
  $$("#loop-route .minor span").slice(2).forEach((el,i)=>el.textContent=number(j+i-1));
  for (const button of $$("[data-loop-point]")) {
    const i=Number(button.dataset.loopPoint), tick=base+i, e=s.at(tick);
    button.dataset.sampleTick=tick;
    button.classList.toggle("now",tick===t);
    button.classList.toggle("coming",tick>t);
    button.classList.toggle("changed",e.flip);
    button.setAttribute("aria-label",`Tick ${tick}, ${e.phase} ${e.bit} at site ${e.site}${e.flip?", flipped after sampling":""}`);
    $("span",button).textContent=tick;
    $$("b",button).forEach((el,n)=>{
      const site=j+n-1;
      el.textContent=s.cell(tick,site);
      el.classList.toggle("read",site===e.site);
    });
  }
}

function display(s,t) {
  const k=roundAt(s,t), e=s.at(t), write=s.at(7+3*k);
  const picked=s.bits[1]==="1"?"R":"D";
  const text={
    NAND:"NAND of R and (C OR D) at site −1.",
    select:`C is ${s.bits[1]}, so ${picked} enters the loop.`,
    write:e?.flip?"Flip this cell after sampling, before the next tick.":"Write the inverted bit one site right.",
    reread:write.flip?"The altered write changes the bit that comes back.":"Read the inverse of the write back at the starting site.",
    store:"Keep the written value one site left. Repeat from here.",
  };
  $("#loop-phase").textContent=e?phases[e.phase]:t===0?"Input":"Loading";
  $("#loop-location").textContent=e?`t ${t} · site ${number(e.site)}`:"t "+t;
  $("#loop-value").textContent=e?e.bit:"C"+s.bits[1];
  $("#loop-value").classList.toggle("write",e?.phase==="write"||!e);
  $("#loop-note").textContent=e?text[e.phase]:t<3?`C selects ${picked}. See its value at tick 6.`:"The selector is finishing its second step.";
  drawRound(s,t,k);
  const active=s.flips.size>0;
  $("#loop-flip").setAttribute("aria-pressed",String(active));
  $("#loop-flip").textContent=active?"Restore ordinary run":"Flip write at t "+write.tick;
  $("#loop-mode").textContent=active?"Diagnostic · flip after t "+s.flips.keys().next().value:"Ordinary run · no flips";
  $("#loop-mode").classList.toggle("changed",active);
  $("#loop-caption").textContent=active?
    "Diagnostic copy. The write row shows the bit before the flip. Rule 30 uses the changed cell for the next tick.":
    "One continuous orbit. Dim rows show upcoming ticks. Select any row in the round diagram to inspect it.";
  $("#loop-length").textContent=s.rounds+" rounds";
  $("#loop-extend").disabled=s.rounds===limit;
  for(const button of $$(".loop-lessons .jump"))button.classList.toggle("active",+button.dataset.loopTick===t);
}

export function loopView({main,params,share,navTo,shareButton,intro}) {
  const initial=params.get("bits")??"", tail=params.get("right")??"";
  const bits=/^[01]{3}$/.test(initial)?initial:"001";
  const right=/^[01]{1,32}$/.test(tail)?tail:"0";
  const requested=Number(params.get("rounds"));
  const rounds=Number.isInteger(requested)&&requested>0?Math.min(limit,requested):8;
  const flip=Number(params.get("flip")??-1);
  const flips=Number.isInteger(flip)&&flip>=0&&flip<rounds?[flip]:[];
  let s=loop(bits,rounds,right,flips);
  main.innerHTML=intro("One-bit feedback loop","Select a bit once. Follow each write back to the loop.",shareButton)+
    `<section class="bench loop" aria-label="One-bit feedback simulation">${setup(s)}
      <div class="workspace">${stage("Input / write","Read")}${monitor()}</div>
      ${controls("checkpoint")}</section>
    <p class="q-caption" id="loop-caption"></p>${lessons()}`;
  const player=new Player(s,display,1.6);
  player.scale(2.25);
  if (params.has("t"))player.seek(Number(params.get("t"))||0);
  else if(!reduceMotion.matches)player.play();

  function link() {
    const data={demo:"loop",bits:s.bits,rounds:s.rounds,right:s.right};
    if (s.flips.size) data.flip=(s.flips.keys().next().value-7)/3;
    return navTo("circuits",{...data,t:player.tick});
  }
  function reload({bits=s.bits, rounds=s.rounds, right=s.right, flips=[...s.flips.keys()].map(t=>(t-7)/3), tick=player.tick}) {
    s=loop(bits,rounds,right,flips);
    player.load(s,tick);
    history.replaceState(null,"",link());
  }
  $("#share").onclick=()=>share(link());
  $$(".loop-inputs button").forEach((btn,i)=>btn.onclick=()=>{
    const bits=[...s.bits];
    bits[i]=String(1-Number(bits[i]));
    btn.setAttribute("aria-pressed",String(bits[i]==="1"));
    $("b",btn).textContent=bits[i];
    reload({bits:bits.join("")});
  });
  $("#loop-right").onchange=e=>reload({right:e.target.value});
  $("#loop-extend").onclick=()=>reload({rounds:Math.min(limit,s.rounds*2)});
  $("#loop-flip").onclick=()=>{
    const k=roundAt(s,player.tick);
    if (s.flips.size) reload({flips:[]});
    else reload({flips:[k],tick:8+3*k});
  };
  for (const button of $$("[data-loop-tick],[data-loop-point]")) button.onclick=()=>{
    player.seek(Number(button.dataset.loopTick??button.dataset.sampleTick));
    if ($(".loop").getBoundingClientRect().top<0) $(".loop").scrollIntoView({block:"start"});
  };
  return player;
}
