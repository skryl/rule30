import {weighted, opcodes, MACRO, MODES, MAX_SIGNS, MAX_SQUARE, SELECTOR} from "./weighted-engine.mjs";
import {$, $$, icon, Player, stage, controls, reduceMotion} from "./player.mjs";
import * as research from "./research.mjs";

const titles={counter:"Displacement",probes:"Two probes",packets:"Packet timing",square:"One probe",phase:"Phase NAND"};
const names={A:"Swap 0 and 1",B:"Swap 1 and 2",M:"Merge 0 and 2",P:"Timed B",N:"Timed A"};
const signed=n=>n<0?"−"+(-n):n>0?"+"+n:"0";
const clean=text=>text.replace(/\s/g,"").replaceAll("−","-").toUpperCase();
const label=word=>word.replaceAll("-","−");
const jump=(t,body,cls="outline")=>`<button class="${cls}" data-wtick="${t}">${body}</button>`;
const delay=(ticks)=>ticks===216?"216 ticks":ticks===228?"228 ticks · +12":"204 ticks · −12";
const tickTitle=t=>`Tick ${t}`;

function timings(table) {
  return `<section class="card weighted-table"><h2>Inspect an opcode</h2>
    <p>Pick a cell to run that packet on the indicated trit. Each cell shows the output and elapsed ticks.</p>
    <div class="w-grid">
      <div class="light">Packet</div>${[0,1,2].map(i=>`<div class="light">In ${i}</div>`).join("")}
      ${Object.entries(table).map(([op,[,outputs,times]])=>`<div class="w-name"><code>${op}</code><span>${names[op]}</span></div>${outputs.map((out,i)=>
        `<button data-wop="${op}" data-from="${i}" aria-label="Run ${op} on ${i}, output ${out} after ${times[i]} ticks" class="${times[i]!==216?"w-special":""}">
          <b>${out}</b><small>${times[i]}</small></button>`).join("")}`).join("")}
    </div>
    <p>P swaps the same states as B and takes 12 extra ticks on input 2. N agrees with A and finishes 12 ticks early on input 1.</p>
    </section>`;
}

function notes(table) {
  const rev=research.weightedRevision??"main", phaseRev=research.phaseRevision??"main";
  return `<section class="card deep weighted-notes"><h2>From time to position</h2>
    <details><summary>How does a sign change the balance?</summary>
    <p>A trit has three possible values. Start at 1. For +, the pair BP runs 1 → 2 → 1 in 216 + 228 = 444 ticks. For −, NA runs 1 → 0 → 1 in 204 + 216 = 420 ticks. For a dot, AA returns to 1 in 432 ticks. Each pair restores the trit and leaves a timing difference of +12, −12 or 0.</p>
    <p>Each opcode occupies 326 cells. A and B are the two swaps in the <a class="source" href="#feedback?demo=packets&amp;machine=trit">trit register</a>. P and N use the following physical tile sequences. The letters inside a packet denote tiles, separate from the opcode names.</p>
    <p><code>P · ${table.P[0]}</code><br><code>N · ${table.N[0]}</code></p></details>
    <details><summary>Why is each unit worth 20 sites?</summary>
    <p>For a program of n packets, start the trit at site 118n. The first packet sits directly to its left. Farther left are the remaining packets in execution order, then copies of a 20-cell tile. Zeros fill the right background. All cells evolve by Rule 30 alone.</p>
    <p>For balance h the packets take 216n + 12h ticks. The trit starts its final wait at 118n + (216n + 12h) − 326n = 8n + 12h. Wait until tick 228n. Each 12 ticks consumes a tile and moves the trit eight sites left, preserving its value. Subtracting 8(n − h) leaves site 20h.</p>
    <p>The browser scans from site −20n for the first mismatch with the periodic tile, then checks all 16 state bits. The mismatch occurs at offset 8, 14 or 1 within a tile for trits 0, 1 or 2 respectively.</p>
    ${research.proof("Displacement","Weighted.counter",rev,163)}</details>
    <details><summary>Why do two probes recognize a balanced word?</summary>
    <p>For m signs, start at site 228m. Prepare one copy of the word, 2m padding tiles, then two copies with + and − exchanged. The first pass gives balance h. At tick 444m the trit starts at 20h. After both inverted passes it starts at −456m − 20h on tick 1332m.</p>
    <p>Read site 14 at the first tick and site −456m + 14 at the second. At balance zero, both probes see bit 14 of trit 1, which is 0. A positive balance puts the first probe in the padding, where bit 14 is 1. A negative balance puts the second probe there. The other bit can vary.</p>
    <p>The sites and times depend only on length. Both samples come from one orbit. The observer checks for two zeros outside the automaton.</p>
    ${research.proof("Balance","Balance.counts",rev,267)}</details>
    <details><summary>How can one fixed site test for equal counts?</summary>
    <p>Let h be the number of + signs minus the number of − signs. The pairs BP, NA and AA contribute a timing change only when the trit starts the pair in state 1. Each pair restores its input trit.</p>
    <p>For each symbol, run a block containing the entire word and a second copy with signs exchanged. Begin with AA for +, BA for − or AB for a dot. These selectors set the trit to 1, 2 or 0. Put B before and after the second copy. B swaps states 1 and 2. Finish with the selector in reverse to restore trit 1.</p>
    <p>A + enables only the first copy and contributes h units of delay. A − enables only the second and contributes −h. A dot contributes zero. Adding the effects of all blocks gives h × h. The encoder only copies symbols and inserts fixed packets.</p>
    <p>For m signs the program uses L = m(4m + 6) packets. Start at site 110L + 8m². At tick 216L + 12m² the trit starts at site 20h². If h is zero, site 14 holds bit 14 of trit 1, which is 0. Otherwise it holds bit 14 of a padding tile, which is 1.</p>
    ${research.proof("Square","Square.counts",rev,231)}</details>
    <details><summary>How does the clock produce a NAND bit?</summary>
    <p>At site 0 put a four-cell clock <code>1001</code>, followed by two copies of the 14-cell guard tile <code>00001000111000</code>. Place all the packets to their right, with the first command next to the starting trit. This demo uses zeros outside the finite patch.</p>
    <p>At tick t the clock starts at site t. Every 12 ticks it changes between <code>1001</code> and <code>1101</code> until the packets finish. A normal packet takes 18 beats. P can add one beat and N can save one. The clock’s second bit therefore records whether the total delay in beats is odd, including negative delays.</p>
    <p>Poll site t + 9 every 12 ticks from tick zero. The first high sample comes 24 ticks after the last packet. At that moment site t + 1 holds the delay parity and site t holds its NAND with the bit “final trit equals 2”. The result is zero precisely when both inputs are one.</p>
    <p>Rule 30 produces the output cell. An external observer watches for the marker. This is a terminal gate. Reusing its output in another instruction remains open.</p>
    ${research.proof("PhaseGate","PhaseGate.first_high",phaseRev,328)}
    ${research.proof("PhaseGate","PhaseGate.gate",phaseRev,422)}
    ${research.proof("PhaseGate","PhaseGate.truth_table",phaseRev,435)}</details>
    <details><summary>What can this counter do?</summary>
    <p>This is a blind counter. The trit controls timing and the prepared packets determine what runs next. A different <a href="#feedback?demo=clocks">clock setup</a> can consume the count and use a zero test in a later instruction. The single-site proof covers every finite word. To keep seeking fast the player shows up to ${MAX_SQUARE} signs for one probe and ${MAX_SIGNS} in the other signed modes.</p>
    ${research.proof("Weighted","Weighted.gates",rev,259)}
    ${research.proof("Weighted","Weighted.Ready.next",rev,287)}
    <a class="source" href="#proof">Proof progress →</a></details>
  </section>`;
}

function controlsBar() {
  return `<form class="bar" id="weighted-editor">
    <label class="preset"><span>Mode</span>
      <select id="weighted-mode" aria-label="Mode">${MODES.map(mode=>`<option value="${mode}">${titles[mode]}</option>`).join("")}</select>${icon("down",14)}
    </label>
    <label id="weighted-start" class="preset" hidden><span>Trit</span>
      <select id="weighted-state" aria-label="Initial trit"><option>0</option><option>1</option><option>2</option></select>${icon("down",14)}
    </label>
    <label id="weighted-input"><span>Word</span><input id="weighted-word" spellcheck="false" autocomplete="off" maxlength="64"></label>
    <button class="solid" type="submit">${icon("play",15)} Run</button>
    <p role="alert" id="weighted-error"></p>
  </form>`;
}

function bench() {
  return `<section class="bench weighted" aria-label="Signed counter simulation">
    ${controlsBar()}
    <div class="workspace">${stage("Packet","Trit")}
      <aside class="monitor">
        <div class="w-status">
          <div class="row spread"><h3 id="w-metric">Balance</h3><span class="minor" id="w-time"></span></div>
          <div class="row"><b id="weighted-balance"></b><span id="w-trit" class="mono"></span></div>
          <div id="w-site" class="minor"></div><code id="w-raw"></code>
        </div>
        <div class="w-now">
          <h3 id="w-step"></h3><div class="row"><code id="w-op"></code><span class="formula" id="w-rule"></span></div>
          <div id="w-clock" class="minor"></div><div class="w-meter"><i></i></div>
          <p id="w-hint"></p>
        </div>
      </aside>
    </div>${controls("packet")}
    <div id="weighted-readout"></div>
  </section>
  <p class="q-caption" id="weighted-caption"></p>`;
}

function phaseReadout(s) {
  const stops=[[s.completed,"Packets done"],[s.end-12,"Last low"],[s.end,"First high"]];
  return `<div class="w-phase-readout">
    <div class="w-phase-bits">
      <div><h3>Odd delay</h3><strong id="w-parity"></strong></div>
      <div><h3>Trit = 2</h3><strong id="w-data"></strong></div>
      <div><h3>NAND</h3><strong id="weighted-verdict"></strong></div>
    </div>
    <div class="w-phase-stops">${stops.map(([t,title])=>
      jump(t,`<span>${title}</span><small>Tick ${t}</small>`,"w-phase-stop")).join("")}</div>
  </div>`;
}

function readout(s) {
  if(s.mode==="phase")return phaseReadout(s);
  const square=s.mode==="square";
  if(s.probes.length)return `<div class="w-pair ${square?"w-single":""}">${s.probes.map(({tick,site},k)=>
    jump(tick,`<b id="w-bit-${k}"></b><span>${square?"Read site 14":"Probe "+(k+1)}<small>Tick ${tick}${square?"":" · site "+site}</small></span>${icon("right",15)}<code id="w-probe-word-${k}"></code>`,"w-probe")).join("")}
    ${square?'<div><h3>Final trit site</h3><strong id="w-square-site"></strong></div>':""}
    <div><h3>${square?"Site 14 = 0?":"Two zeros?"}</h3><strong id="weighted-verdict"></strong></div></div>`;
  return `<div class="w-location">
    <div><h3>Signed balance</h3><div class="w-scale"><i></i><b></b></div>
      <div class="row spread minor"><span>−${s.word.length}</span><span>0</span><span>+${s.word.length}</span></div></div>
    <div><h3>Displacement at tick ${s.end}</h3><strong id="weighted-verdict"></strong></div>
    ${jump(s.end,`Final read ${icon("right",15)}`)}
  </div>`;
}

function squareLesson(s) {
  const m=s.word.length, width=4*m+6;
  const blocks=[...s.word].map((c,i)=>jump(s.events[(i+1)*width].tick,
    `<b>${label(c)}</b><span>${SELECTOR[c]}</span>`,"w-letter")).join("");
  return `<h2>One cell answers the question</h2>
    <p>Read site 14 at tick ${s.end}. A zero means equal numbers of + and − signs. A one means unequal counts. Only the length sets the clock.</p>
    <p>Let h be the balance of the whole word. Each + adds h units of delay, each − subtracts h and each dot adds zero. The result is h². Each unit lasts 12 ticks.</p>
    ${blocks?`<h3>Jump to the end of a block</h3><div id="w-letters">${blocks}</div>`:""}
    <p>${m} signs · ${s.n} packets · start at site ${s.start}. Try up to ${MAX_SQUARE} signs, including dots.</p>
    <div class="w-examples">${["++-","+-.", "--+"].map(word=>`<button class="outline" data-wword="${word}">${label(word)}</button>`).join("")}</div>
    <button class="plain" id="w-switch">See the displacement ${icon("arrow",16)}</button>`;
}

function blockLabel(s,index) {
  const m=s.word.length, width=4*m+6, k=Math.floor(index/width), j=index%width;
  const stage=j<2?"Select":j<2*m+2?"Word":j===2*m+2?"Swap":j<4*m+3?"Flipped":j===4*m+3?"Swap":"Undo";
  return `Block ${k+1} · ${label(s.word[k])} · ${stage}`;
}

function phaseLesson(s) {
  const examples=[["AAA",0,0,1,672],["AAB",0,1,1,672],["NAA",1,0,1,660],["NAB",1,1,0,660]];
  return `<h2>Try all four NAND inputs</h2>
    <p>Choose a row to run three packets starting in trit 1. Replacing the first A with N saves one 12-tick beat. The last A or B sets the final trit to 0 or 2.</p>
    <div class="w-truth">
      <div><span>Word</span><span>Odd</span><span>Trit = 2</span><span>NAND</span><span>Tick</span></div>
      ${examples.map(([word,odd,data,out,t])=>`<button data-phase="${word}" aria-pressed="${s.word===word && s.initial===1}">
        <code>${word}</code><span>${odd}</span><span>${data}</span><b>${out}</b><span>${t}</span></button>`).join("")}
    </div>
    <p>The marker stays low until the output is ready. At the first high sample, read the NAND bit directly from the leftmost green cell.</p>
    <p>An outside reader detects the marker. The proof ends here. Whether another instruction can use this result remains open.</p>`;
}

function lesson(s) {
  if(s.mode==="phase")return phaseLesson(s);
  if(s.mode==="square")return squareLesson(s);
  const test=s.mode==="probes", raw=s.mode==="packets";
  const ends=s.events.filter(e=>e.pass===1 && (raw||e.index%2===1));
  const buttons=ends.map((e,i)=>jump(e.tick,`<b>${label(s.word[i])}</b><span>${raw?e.duration:MACRO[s.word[i]]}</span>`,"w-letter")).join("");
  return `<h2>${test?"Check for two zeros":raw?"Program the trit":"Read a signed balance"}</h2>
    <p>${test?`Read the word once, then twice more with the signs exchanged. Every ${s.word.length}-symbol word uses the same schedule. The highlighted cell in each 16-cell strip is the probe. Two zeros mean the counts of + and − are equal.`:
    raw?`Each A, B or M takes 216 ticks. P and N can change the total by 12 ticks, depending on the trit. Each extra 12 ticks adds one to the balance. Each saved 12 subtracts one.`:
    `Enter + to add one, − to subtract one or a dot to keep the balance. Each sign uses two packets and restores trit 1. The final site is 20 times the balance.`}</p>
    <h3>${test?"First pass":raw?"Packet times":"Sign pairs"} · jump to a result</h3>
    <div id="w-letters">${buttons}</div>
    <p>${test?`The first probe reads site 14 at tick ${s.probes[0].tick}. The second reads site ${s.probes[1].site} at tick ${s.end}. Only the external observer compares those bits.`:
       `The program starts with ${s.n} packet${s.n===1?"":"s"} to the left of site ${s.start}. At tick ${s.end} the browser finds the trit by scanning the actual Rule 30 row.`}</p>
    <h3>Try another word</h3>
    <div class="w-examples">${["++-+", "++--", "--+-"].map(word=>`<button class="outline" data-wword="${word}">${label(word)}</button>`).join("")}</div>
    <div class="w-links"><button class="plain" id="w-switch">${test?"See the displacement":"Try the two probes"} ${icon("arrow",16)}</button>
    <button class="plain" id="w-square">Try one probe ${icon("arrow",16)}</button>
    <button class="plain" id="w-phase">Phase NAND ${icon("arrow",16)}</button></div>`;
}

function displayReadout(s,t,e) {
  const verdict=$("#weighted-verdict");
  if(s.probes.length){
    if(s.mode==="square")$("#w-square-site").textContent=t<s.end?"20 × h²":`20 × ${s.score} = ${s.events.at(-1).site}`;
    s.probes.forEach(({tick,bit,raw},i)=>{
      const b=$("#w-bit-"+i);
      b.textContent=t>=tick?bit:"·";
      b.parentElement.classList.toggle("w-read",t>=tick);
      $("#w-probe-word-"+i).innerHTML=t>=tick ? raw.slice(0,14)+"<em>"+bit+"</em>"+raw[15] : "·".repeat(16);
    });
    verdict.textContent=t<s.end?"Waiting":s.accepted?"Balanced":"Unequal";
  }else{
    const pointer=$(".w-scale b");
    pointer.style.left=(50+50*e.balance/Math.max(1,s.word.length))+"%";
    verdict.textContent=t<s.end?"20 × final balance":`${signed(s.decoded.site)} sites`;
  }
  verdict.classList.toggle("w-revealed",t===s.end);
  for(const b of $$(".w-letter")){
    b.classList.toggle("w-read",+b.dataset.wtick<=t);
    b.setAttribute("aria-current",+b.dataset.wtick===e.tick?"step":"false");
  }
}

function displayPhase(s,e,next,poll) {
  const {tick,site,raw,marker}=poll;
  const done=tick>=s.completed;
  $("#w-metric").textContent="Marker";
  $("#weighted-balance").textContent=marker;
  $("#w-time").textContent=tickTitle(tick);
  $("#w-trit").textContent="Trit "+e.state;
  $("#w-site").textContent=`Sites ${tick} to ${site}`;
  $("#w-raw").innerHTML=[...raw].map(c=>`<span>${c}</span>`).join("");
  $("#w-parity").textContent=marker?s.report.parity:done?s.polls[s.completed/12].raw[1]:"·";
  $("#w-data").textContent=done?Number(e.state===2):"·";
  $("#weighted-verdict").textContent=marker?s.report.nand:"·";
  $("#weighted-verdict").classList.toggle("w-revealed",!!marker);
  $("#w-step").textContent=next?`Packet ${next.index+1} of ${s.n}`:marker?"Terminal output":"Packets complete";
  $("#w-op").textContent=next?next.op:marker?"NAND":"Wait";
  $("#w-rule").textContent=next?`${e.state} → ${next.state}`:marker?
    `${s.report.parity}, ${Number(e.state===2)} → ${s.report.nand}`:`Trit ${e.state}`;
  $("#w-clock").textContent=next?delay(next.duration):marker?`Output site ${tick}`:`Delay ${signed(s.balance)} beats`;
  $("#w-hint").textContent=marker?`The marker at site ${site} is high. Read the NAND bit now.`:
    done?"The trit has met the clock. The marker is still low.":
    next.duration===204?"N saves one beat. The clock changes phase.":
    next.duration===228?"P adds one beat. The clock changes phase.":
    "After 18 beats, the clock returns to its starting phase.";
  for(const b of $$(".w-phase-stop"))b.setAttribute("aria-current",tick===+b.dataset.wtick?"step":"false");
}

export function weightedView({main,params,share,navTo,shareButton,intro,packets}) {
  const spec=packets.trit, table=opcodes(spec);
  main.innerHTML=intro("Signed counter","Count + and − signs using the trit’s position. Only an outside reader can test the balance for zero.",shareButton)+
    bench()+`<div class="columns weighted-lab"><section class="card" id="weighted-lesson"></section>${timings(table)}</div>`+notes(table);
  const subtitle=$(".intro p",main), original=subtitle.textContent;
  const mode=$("#weighted-mode"), word=$("#weighted-word"), state=$("#weighted-state"), error=$("#weighted-error");
  let player,last;
  const link=t=>navTo("feedback",{demo:"weighted",mode:player.sim.mode,word:player.sim.word,state:player.sim.initial,t});
  function display(s,t) {
    const k=s.stepAt(t), e=s.events[k], next=s.events[k+1];
    $(".w-meter i").style.width=(next?(t-e.tick)*100/next.duration:100)+"%";
    if(s.mode==="phase"){
      const poll=s.polls[Math.floor(t/12)];
      if(last!==poll)displayPhase(s,e,next,poll);
      last=poll;
      return;
    }
    if(!s.end)$("#scrub").style.setProperty("--pct","0%");
    if(last===e)return;
    last=e;
    const probes=s.mode==="probes", square=s.mode==="square";
    $("#w-metric").textContent=square?"Delay / 12":probes?"First pass":"Balance";
    $("#weighted-balance").textContent=signed(probes && k>s.n?s.balance:e.balance);
    $("#w-time").textContent=tickTitle(e.tick);
    $("#w-trit").textContent="Trit "+e.state;
    $("#w-site").textContent="Read at site "+e.site;
    $("#w-raw").textContent=e.raw;
    const packet=next && next.op!=="pad";
    $("#w-step").textContent=!next?"Final read":!packet?"Padding":square?blockLabel(s,next.index):probes?`Pass ${next.pass} of 3`:
      s.mode==="counter"?`Sign ${1+Math.floor(next.index/2)} · ${label(s.word[Math.floor(next.index/2)])} ${MACRO[s.word[Math.floor(next.index/2)]]}`:`Packet ${next.index+1} of ${s.n}`;
    $("#w-op").textContent=packet?next.op:next?"Wait":"Done";
    $("#w-rule").textContent=next?`${e.state} → ${next.state}`:`Trit ${e.state}`;
    $("#w-clock").textContent=packet?delay(next.duration):next?`${next.count} tile${next.count===1?"":"s"} · ${next.duration} ticks`:tickTitle(s.end);
    $("#w-hint").textContent=!next?(square?"The observer reads one cell at site 14.":probes?"The observer compares the two probe bits.":"Read the trit’s position relative to site 0."):
      !packet?"Every 12 ticks, move eight sites left and keep the trit.":
      next.duration===228?"P takes 12 extra ticks on trit 2.":next.duration===204?"N saves 12 ticks on trit 1.":
      next.op==="M"?"Send 1 to 2 and both other states to 1.":
      ["A","N"].includes(next.op)?"Exchange 0 and 1. Keep 2.":"Exchange 1 and 2. Keep 0.";
    displayReadout(s,t,e);
  }
  function load(kind,text,q=1,t=0,run=false) {
    if(!text && kind!=="square" && kind!=="phase")throw Error("Enter a word to run.");
    const s=weighted(spec,text,{mode:kind,state:q});
    const phase=kind==="phase", raw=kind==="packets" || phase, test=kind==="probes", square=kind==="square";
    subtitle.textContent=phase?"A moving clock and a trit produce one NAND bit. Watch for the first high marker.":original;
    $(".weighted").classList.toggle("w-phase",phase);
    $(".weighted .legend .data").textContent=phase?"Output":"Trit";
    mode.value=kind;
    state.value=q;
    $("#weighted-start").hidden=!raw;
    $("#weighted-input span").textContent=raw?"Packets":"Word";
    word.value=text;
    word.setAttribute("aria-label",raw?"Packet sequence":"Signed word");
    error.textContent="";
    $(".weighted .legend .pulse").textContent=phase?"Marker":s.probes.length?"Probe":"Packet";
    $("#weighted-readout").innerHTML=readout(s);
    $("#weighted-lesson").innerHTML=lesson(s);
    $("#weighted-caption").textContent=phase?"Sample every 12 ticks. Purple follows the marker. When it rises, the green pair gives NAND on the left and delay parity on the right.":square?"Green follows the trit. Purple marks site 14 near the final tick. The observer reads this one bit. The trit cannot branch on it.":test?"Purple marks the probe column near each scheduled read. Green follows the trit. The displayed balance tracks the first pass.":
      "Purple follows an incoming packet. The green guide lights all 16 trit cells at each read. Only Rule 30 updates the row.";
    const rate=phase?84:square?720:test?300:150;
    if(player){
      player.tps=rate;
      player.load(s,t);
      history.replaceState(null,"",link(player.tick));
    }else{
      player=new Player(s,display,rate);
      if(t)player.seek(t);
    }
    player.scrub.disabled=player.playButton.disabled=!s.end;
    if(run && s.end)player.play();
  }
  function execute(kind,text,q=1) {
    load(kind,text,q,0,true);
    if($(".weighted").getBoundingClientRect().top<0)$(".weighted").scrollIntoView({block:"start"});
  }
  $("#share").onclick=()=>share(link(player.tick));
  $("#weighted-editor").onsubmit=evt=>{
    evt.preventDefault();
    try{execute(mode.value,clean(word.value),+state.value);}
    catch(err){error.textContent=err.message;}
  };
  word.oninput=()=>{error.textContent="";};
  const validSigns=text=>text.length<=MAX_SIGNS && /^[+.-]+$/.test(text);
  const signs=()=>validSigns(clean(word.value))?clean(word.value):"++-+";
  const squareWord=()=>signs().length<=MAX_SQUARE?signs():"+-.";

  mode.onchange=()=>load(mode.value,mode.value==="phase"?"NAB":mode.value==="packets"?"BPNA":mode.value==="square"?squareWord():signs());
  state.onchange=()=>{
    const draft=word.value;
    load(mode.value,player.sim.word,+state.value,player.tick);
    word.value=draft;
  };
  for(const b of $$(".w-grid button"))b.onclick=()=>execute(mode.value==="phase"?"phase":"packets",b.dataset.wop,+b.dataset.from);
  for(const area of [$("#weighted-readout"),$("#weighted-lesson")])area.onclick=evt=>{
    const b=evt.target.closest("button");
    if(!b)return;
    if(b.dataset.wtick!==undefined){
      player.seek(+b.dataset.wtick);
      if($(".weighted").getBoundingClientRect().bottom<400)$(".weighted").scrollIntoView({block:"start"});
    }else if(b.dataset.wword)execute(mode.value==="packets"?"counter":mode.value,b.dataset.wword);
    else if(b.id==="w-switch")execute(player.sim.probes.length?"counter":"probes",signs());
    else if(b.id==="w-square")execute("square",squareWord());
    else if(b.id==="w-phase" || b.dataset.phase)execute("phase",b.dataset.phase || "NAB");
  };
  const kind=MODES.includes(params.get("mode"))?params.get("mode"):"counter";
  // A hand-written hash may include literal plus signs, which URLSearchParams
  // decodes as spaces. Share links use the unambiguous percent encoding.
  const value=clean((params.get("word")??"").replaceAll(" ","+"));
  const raw=kind==="packets" || kind==="phase";
  const text=kind==="phase"?(params.has("word")&&/^[ABMPN]*$/.test(value)&&value.length<=2*MAX_SIGNS?value:"NAB"):
    raw?(/^[ABMPN]+$/.test(value)&&value.length<=2*MAX_SIGNS?value:"BPNA"):
    kind==="square"?(params.has("word") && value.length<=MAX_SQUARE && /^[+.-]*$/.test(value)?value:"+-."):
    validSigns(value)?value:kind==="probes"?"++--":"++-+";
  const q=raw&&["0","1","2"].includes(params.get("state"))?+params.get("state"):1;
  load(kind,text,q,+params.get("t")||0,!params.has("t")&&!reduceMotion.matches);
  return player;
}
