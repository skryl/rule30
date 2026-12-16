import {scanMonitor} from "./rule110.mjs";
import {rounds} from "./round-view.mjs";
import {livePanel,updateLive} from "./monitor-notes.mjs";
import {growth} from "./growth-engine.mjs";
import {editable} from "./memory-engine.mjs";
import {storage,storageRun} from "./storage-engine.mjs";
import {storageLesson,storageCaption,storageTitles} from "./storage-notes.mjs";
import {programs,programRun} from "./program-engine.mjs";
import {headings,caption,programLesson} from "./program-notes.mjs";
import {$,$$,icon,Player,stage,controls,reduceMotion} from "./player.mjs";
import {clockRun,modes} from "./clock-engine.mjs";
import {limits} from "./zero-engine.mjs";
import {proof,clockRevision,zeroRevision} from "./research.mjs";

const titles={
  zero:["Test a count for zero","A clock hands the answer to the next packet. Compare +− with ++ and watch the final timing."],
  square:["Compare two counts","Each sign selects a block of packets. Squaring the difference makes either sign safe to test."],
  countdown:["Count down to zero","One row gives a series of ones, then a zero. The clock takes 384 ticks between polls."],
  latch:["Program the clock","Use seven commands to change a running delay. The clock remembers its parity."],
  loop:["A loop with two speeds","One bit decides which round takes longer. Flip a cell and follow the change into the next cycle."],
  four:["A four-phase clock","Count in twelves, test for a phase and write the answer back into the same orbit."],
  memory:["Rewrite and reread a bit","One pair of packets repeats forever. Switching a single site changes all subsequent reads."],
};
const site=x=>String(x).replace("-","−");
const tag=(file,name,line,rev=clockRevision)=>proof(file,file+"."+name,rev,line);
const jump=(mode,title,sub,params="")=>`<a class="clock-example" href="#circuits?demo=clocks&mode=${mode}${params}"><b>${title}</b><span>${sub}</span>${icon("arrow",15)}</a>`;
const clean=(text,mode)=>text.trim().replaceAll("−","-").replace(/\s+/g,mode==="four"||mode==="batch"?" ":"").toUpperCase();

export const groups={
  "Writes and routing":["banks","address","tape","flow","send","store","reread","bank"],
  "Lookup and alarms":["dot","match","alarm","collision"],
  "NOR circuits":["nor","choice","relay"],
  "Registers and counters":["coupled","sequence","scale","signed","archive","seven","actions"],
};
export const newGroups={
  "Queue bits and retries":["drain","repeater","flaglink","miss2","dyad","bitqueue","nandpair"],
  "Stationary oscillators":["qbinary","qfour","qtrigger","qfree","qchord","qport","qflag","qreturn","reel","loopback","triplet","fourtag","station4","taglink","poll","rivet","scanmeter","thirteen","meter","recall85","plane","vote","cadence","exchange","repetition","pairfeed","forge","tripwire","wheel","holly","qduo","qneedle","qpocket","qstop"],
  "Simulation":["scan110","fold110","atlas110","twice110","fold2","strip110","ring110","pulse110","bell110"],
  "Generated inputs and repeated tests":["qmatch","qislands","qspruce"],
  "External reading and physical alarms":["qreader","qalias","qpanel","qcut","qgrove"],
  "Queue signals and command gates":["qpriority","qcommon","qcopy","bdot","bedge","bcollide","bcut"],
  "Live register inputs":["qsum","qthree","bglimpse","bselect","bpair"],
  "Live comparisons":["qsync","qcompare","qsplit","qpace","qdirect","qchild","qswap"],
  "Generated letters and gates":["qecho","qdock","qbeat","qgap","bocto","bquint","rrail"],
  "Generated heads and returns":["qgrow","qlane","qretry","qseed","qspan","qfront","rdrum","rlive","btwist","btorch"],
  "Marked commands and memory":["qduet","qmast","qrunway","qendless","qcanopy","qrestore","qfork","racorn","bwell","bchain2","rpair"],
  "Stationary halt tests":["qcanal","qnor","qrearm","bgrow","sparse","qtwin","brelay","qswitch","batch","shutter","qcycle","qfirst","qsieve","bstation","aperture"],
  "Cyclic tag systems":["siren","bell","qcontact","tagqueue","tagmark"],
  "Allocation and width":["tide","walk","slots","reclaim"],
  "Repeated decisions":["stopcell","threegate","equity","sweepread","tritloop"],
  "Memory and control":["renew","balances","gray","deck","listen"],
  "Writing and reading":["writeback","twowrites","routed","glider","seam"],
  "Counters and carries":["duplex","fourkey","carryscan","walltest"],
  "Read and return":["shuttle","rayread","ribbon"],
  "Stationary latch":["mxprogram","mxloop","mxalarm"],
  "Stored answers":["cascade","quadpair","quadrecall","quadlag","quadops"],
  "Repeating gates":["vault","speednand","sampler","cues","journey","lasting"],
  "Four-state programs":["dfa","duetgates","duetloop","duetwatch"],
  "Program the scanner":["write","writegate","gatepair"],
  "Stationary scanner":["scanner","scanraw"],
  "Binary subtraction":["borrow","twopass","fourpass"],
  "Control from timing":["stagger","rate","rhythm"],
  "Use a comparison":["junction","eqcounter","port"],
  "Moving registers":["compass","addressed"],
  "A running clock":["marked","outpost","remotegate","returnline"],
  "Countdown and control":["counted","distance","far","quarter"],
  "Returning signals":["remote","quad","radial","pace","timed"],
  "Moving targets":["switch","contact","ripple","dyadic","transit"],
  "Counting blocks":["unary","policy","handoff","counterflip"],
  "Two stored results":["dualread","third","drive","bankroute","bankpoll","bankflip"],
  "Linked gates":["compose","outputs","travelpair","frontnor"],
  "Growing memory":["grow","append","fresh","couple","boundary","edge","sweeps"],
  "After a clear":["recall","reload","tasks","storecmd","select"],
  "Eight-tick clock":["quick","gate8","chain8","beacon"],
  "Stored targets":["mini","supply","target","twin","front"],
  "Programmable decisions":["live","schedule","adder"],
  "Decisions and alarms":["watch","watchgate","sensor","fork","echo"],
  "Multiple writes":["retain","fuse","dual","twice","wave","dispatch","rotor"],
  "Addresses and detection":["tables","trip","marker","capture","balance"],
};
function modeOptions(options){
  const entries=keys=>keys.map(k=>`<option value="${k}">${options[k][0]}</option>`).join("");
  return options===storage||options===growth?Object.entries(options===growth?newGroups:groups).map(([name,keys])=>
    `<optgroup label="${name}">${entries(keys)}</optgroup>`).join(""):entries(Object.keys(options));
}
function layout(options){
  return `<section class="bench clocks" aria-label="Clock control simulator">
    <form class="bar" id="c-form">
      <label class="choose">Mode <span class="preset"><select id="c-mode">
        ${modeOptions(options)}
      </select>${icon("down",14)}</span></label>
      <label id="c-state-label" class="choose"><span></span><span class="preset"><select id="c-state"></select>${icon("down",14)}</span></label>
      <label id="c-program"><span></span><input id="c-word" class="mono" type="text" maxlength="64" autocomplete="off" spellcheck="false"></label>
      <label id="c-after">Then <input id="c-future" class="mono" type="text" maxlength="16" autocomplete="off" spellcheck="false"></label>
      <button class="solid" id="c-run">${icon("play",13)} Run</button>
      <button class="outline" id="c-flip" type="button">Flip one cell</button>
      <span id="c-error" role="alert"></span>
    </form>
    <div class="workspace">
      ${stage("Register","Read bit")}
      <aside class="monitor">
        <div>
          <div class="row spread"><h3 id="c-role"></h3><button class="minor" id="c-inspect"></button></div>
          <div class="row c-read"><b id="c-value" class="mono"></b><strong id="c-action"></strong></div>
          <div class="row spread"><span class="minor" id="c-site"></span><span class="minor" id="c-width"></span></div>
          <div id="c-bits" role="img"></div>
          <button id="c-rows" aria-controls="c-live" hidden></button>
        </div>
        <div>
          <div class="row spread"><h3 id="c-number"></h3><span class="minor" id="c-wait"></span></div>
          <p id="c-info"></p>
          <button class="minor" id="c-follow"></button>
        </div>
      </aside>
    </div>
    ${controls("checkpoint")}
    <section id="c-live" hidden></section>
    <section class="scan-grid" id="c-scans" hidden></section>
    <div class="clock-tape"><h3>Checkpoints</h3><div id="c-events"></div></div>
  </section>
  <p class="q-caption" id="c-caption"></p>
  <div class="columns" id="c-lessons"></div>`;
}

function countLesson(s) {
  const countdown=s.mode==="countdown", square=s.mode==="square";
  return `<section class="card"><h2>${countdown?"When does it stop?":"How does a delay become a bit?"}</h2>
    <p>Each plus adds one to a count, each minus subtracts one, and a dot leaves it alone. ${square?
      "Use two copies of the same word in a multiplication program to square the difference. Either sign is safe.":
      "The final count must be zero or positive. Use Equal counts for negative totals."}</p>
    <p>${countdown?"Every 384 ticks, the clock asks whether the reader has arrived. Starting at the scheduled poll, you see one trit 1 per unit, then a trit 0. Earlier polls also report 1.":
      "An arriving reader changes the header. If it arrives at the scheduled return, the next trit is 0. A positive count keeps two guard tiles intact for at least 36 more ticks, producing trit 1."}</p>
    <p>${countdown?"The animation starts just before the first scheduled poll. Rewind to see the full run.":
      "Enter up to eight packets in Then. A, B and M are swaps and a merge. P and N change timing. Leave it empty to stop at the test."}</p>

    <details><summary>Clock, schedule and proof</summary>
      <p>The clock has 27 cells. Its guard has 40. They travel right one site per tick. Read sites ${s.tick} through ${s.tick+15} at tick ${s.tick}. Offset 8 distinguishes the two trits.</p>
      <p>${countdown?"The seed uses 32 copies of the signed program. The total is the number of additional periods until the last poll.":
        "Three program copies separate the arrivals by at least 36 ticks. An inverse scan prepares the next packets to appear next to the new trit. The scan uses only the length and the requested continuation."}</p>
      ${tag("Countdown","Loaded.poll",90,zeroRevision)}
      ${countdown?tag("ZeroTest","signs",160,zeroRevision):tag("Preload","ready",116,zeroRevision)+tag("ZeroTest",square?"counts":"respond",square?128:109,zeroRevision)}
    </details></section>
    <section class="card"><h2>Change just the signs</h2>
      <p>Both two-letter examples use the same header and prepare the same B and P packets. The new trit controls how long P takes.</p>
      ${jump("zero","+− · Zero","432 ticks after test","&word=%2B-&t=3540")}
      ${jump("zero","++ · Positive","444 ticks after test","&word=%2B%2B&t=3552")}
      ${jump("square","−. · Negative","Square first")}
      ${jump("countdown","++ · Count down","Read 1, 1, 0")}
      <p>The test consumes the count. Supporting a growing memory that can be updated repeatedly remains open.</p>
    </section>`;
}

function registerLesson(s,latch) {
  const small=s.mode==="latch"||s.mode==="loop";
  const change=d=>d>0?"+"+d:site(d);
  return small?`<section class="card"><h2>Choose a clock instruction</h2>
    <p>Use up to twelve digits. W writes the starting bit into the clock. R reads it back. Select an input below to try a single instruction.</p>
    <div class="c-ops"><span>Code</span><span>Action</span><span>In 0</span><span>In 1</span>
    ${Object.entries(latch.ops).map(([name,[,d]],i)=>`<b>${i}</b><span>${name.replaceAll("_"," ")}</span>${d.map((delay,b)=>`<a href="#circuits?demo=clocks&mode=latch&word=${i}&state=${b}&t=${768+delay*12}" title="Run ${name} on ${b}">${change(delay)}</a>`).join("")}`).join("")}</div>
    <p>The two columns show the change in delay. Each instruction takes 504 ticks plus 12 per unit of change. Odd changes flip the bit.</p>
    <details><summary>Follow the register</summary>
      <p>Every instruction occupies 760 cells. Read the clock at offset 26. The ending trit holds the same bit at offset 1. After the final wait the total delay h is stored at position 20h.</p>
      ${tag("PhaseLatch","checkpoint",142)}${tag("PhaseLatch","readout",243)}</details>
    </section><section class="card"><h2>Can a single flip persist?</h2>
    <p>The repeating version uses 1 followed by 5. At tick 780 the phase bit at site −354 is zero. Flip just this cell after sampling it. The next packet takes 504 ticks instead of 528.</p>
    <p>Two rounds take 3,072 ticks in both runs. Compare the bit at tick 3,852. The program returns to the same site in the two runs, carrying opposite bits.</p>

    ${jump("loop","Ordinary run","Tick 3,852","&t=3852")}
    ${jump("loop","Flip one cell","Tick 3,852","&flip=1&t=3852")}
    ${jump("four","Four phases","Test a residue")}
    <details><summary>Prove the loop lasts forever</summary>
      <p>A 2,260-cell period on the left supplies all future packets. The trit goes back into the clock on each round. The proof allows any cells to the right of the starting register.</p>
      ${tag("ClockLoop","checkpoints",79)}${tag("ClockLoop","retention",100)}</details></section>`:
    `<section class="card"><h2>Run a four-phase instruction</h2>
    <p>Type up to six digits separated by spaces. Each digit tells the clock how many beats to wait before testing for phase 2. Every beat adds 1 modulo four.</p>
    <p><b>Read</b> takes 912 ticks. It returns trit 1 for phase 2 and trit 0 otherwise. <b>Write</b> takes 864 ticks and doubles this result to start in phase 2 or 0.</p>
    <p>Add <b>C</b> to use a conditional write. Trit 0 chooses phase 1 in 804 ticks. Trit 1 chooses phase 2 in 828 ticks.</p>
    ${jump("four","2C · from phase 0","828 ticks","&state=0&word=2C&t=1764")}
    ${jump("four","2C · from phase 1","804 ticks","&state=1&word=2C&t=1740")}
    <details><summary>Read the two phase bits</summary>
      <p>All four phases start with the same trit. Offsets 89 and 125 of the 230-cell register give the low and high bits. Two extra waits turn the phase-2 test into a test for divisibility by four.</p>
      ${tag("ClockFour","first",48)}${tag("ClockFour","program",87)}</details>
    </section>

    <section class="card"><h2>Store a bit indefinitely</h2>
      <p>Encode 0 as phase 0 and 1 as phase 2. Omit waiting and repeat the read and write packets. After 1,776 ticks the clock reappears 810 sites left with the same phase.</p>
      <p>At tick 1,776 try toggling site −686, offset 124 in the clock. The trit at the next read switches, and the new bit persists through every later copy.</p>
      ${jump("memory","No edit","Tick 2,688","&t=2688")}
      ${jump("memory","One intervention","Tick 2,688","&t=2688&flip=1")}
      ${jump("latch","Seven instructions","Program delays")}
      <details><summary>Prove retention in both directions</summary>
      <p>The 2,586-cell left period alternates the same two packets. Editing a single cell after any completed write works on either starting value.</p>
      ${tag("ClockFour","flip_read",126)}${tag("ClockFour","retention",133)}</details>
    </section>`;
}

function scanRows(scans,t){
  return `<div class="row spread"><h3>Growing word</h3><span class="minor">Pass · digit count</span></div>`+
    scans.map((word,n)=>{
      const done=Math.min(word.length,Math.max(0,t-n+1));
      return `<div class="scan-row"><b>${n}</b><span>${[...word].map((digit,i)=>
        `<i class="${i>=done?"unread":n&&i>=word.length-4?"added":""} ${n+i===t?"now":""}" title="Pass ${n} · Digit ${i} · Tick ${n+i}">${i<done?digit:"·"}</i>`).join("")}</span><b>${done} / ${word.length}</b></div>`;
    }).join("");
}


export function clockView({main,params,share,navTo,shareButton,intro,spec,demo="clocks"}) {
  const memory=demo==="growth"||demo==="storage",extended=memory||demo==="programs";
  const options=demo==="growth"?growth:memory?storage:extended?programs:modes;
  const describe=memory?storageTitles:extended?headings:titles;
  const runSim=memory?storageRun:extended?programRun:clockRun;
  const mode=Object.hasOwn(options,params.get("mode"))?params.get("mode"):Object.keys(options)[0];
  const word=clean(params.get("word")??options[mode][1],mode);
  let sim;
  try {
    sim=runSim(spec,{mode,word,state:params.has("state")?Number(params.get("state")):options[mode][4]??0,flip:params.get("flip")==="1",
      future:clean(params.get("future")??"BP","")});
  }catch{sim=runSim(spec,{mode});}
  main.innerHTML=intro(...describe[sim.mode].slice(0,2),shareButton)+layout(options);
  $(".bench",main).setAttribute("aria-label",demo==="growth"?"Growing memory simulator":memory?"Readback simulator":extended?"Program simulator":"Clock control simulator");
  let player,last;
  function setup(s){
    const m=s.mode,count=Object.hasOwn(limits,m),flip=editable.has(m)||["loop","memory","selector","chain","forward","store","bank","reread"].includes(m);
    const state=extended?!!options[m][3]:m==="latch"||m==="four"||m==="memory";
    $(".intro h1").textContent=describe[m][0];
    $(".intro p").textContent=describe[m][1];
    $("#c-mode").value=m;
    $("#c-rows").hidden=!s.ruleScan&&!s.ruleStrip&&!s.ruleWave;
    $("#c-state-label").hidden=!state;
    $("#c-state-label span").textContent=extended?({tagqueue:"Program",tide:"Remote bit",threegate:"Remote bit",equity:"Command",renew:"First +1",balances:"Flip site",deck:"Address",listen:"Initial Z",writeback:"Flip site",duplex:"Direction",fourkey:"DBAC",rayread:"Visit",recall:"AB",quadops:"Flag",vault:"H",speednand:"Bit",journey:"Bit",lasting:"Bit",dfa:"Start",duetgates:"Start",duetloop:"Start",duetwatch:"Start",gatepair:"ABC",writegate:"AB",rate:"AB",rhythm:"AB",stagger:"ABC",port:"Switch",borrow:"Borrow",addressed:"A",far:"AB",quarter:"AB",marked:"AB",outpost:"VUW",remotegate:"VU",returnline:"V",counted:"Route",remote:"PQ",radial:"PQAB",pace:"AB",timed:"ABC",switch:"X",ripple:"ABC",policy:"AB",handoff:"AB",counterflip:"AB",dualread:"AB",third:"ABC",drive:"AB",bankroute:"AB",bankpoll:"AB",compose:"AB",outputs:"AB",travelpair:"XY",frontnor:"XY",reload:"ABC",select:"AB",gate8:"ABC",beacon:"AB",front:"Gate",live:"Inputs",twin:"AB",target:"X",mini:"X",supply:"X",watchgate:"AB",sensor:"On hit",couple:"XY",echo:"Inputs",boundary:"Bit",edge:"AB",grow:"Pass",twice:"V",dispatch:"Input",wave:"Selector",dual:"XY",trip:"Input",capture:"Phase",banks:"S XX YY R",address:"AB S MM R",coupled:"XX YY",sequence:"ABCD",tape:"UV",alarm:"State",store:"Input",actions:"DCBA",reread:"First visit",add:"Phase",router:"ABD",pulses:"TAB",lookup:"ABCD",paired:"ABCDZ",single:"ABCDZ",toffoli:"TXAB",tiles:"XY",five:"State",forward:"Bit"}[m]??"Flag"):m==="four"?"Phase":"Bit";
    const total=extended?options[m][3]:m==="four"?4:2;
    const label=k=>m==="tagqueue"?["1, 0","0, empty","1, 1"][k]:
      m==="equity"?["01","00"][k]:
      m==="renew"?["U","V"][k]:
      m==="balances"?["First decision","New U","New V","B on a tie"][k]:
      m==="deck"?["0 · Left","1 · Right"][k]:
      m==="writeback"?["113 · Write","109 · NAND"][k]:
      m==="duplex"?["Down","Up"][k]:
      m==="fourkey"?k.toString(2).padStart(4,"0"):
      m==="rayread"?s.word.split("/")[k]:
      m==="counted"?(k>3?"Long":"Short")+" · "+(k&3).toString(2).padStart(2,"0"):
      ["dfa","duetgates","duetloop","duetwatch"].includes(m)?k+" · "+(k&1)+(k>>1):
      m==="lookup"?[...k.toString(2).padStart(4,"0")].reverse().join(""):
      m==="sensor"?["Rescan","Latch"][k]:
      m==="front"?["NAND","Y → X"][k]:
      ["recall","reload","select","quadops","vault","speednand","journey","lasting","dfa","duetgates","duetloop","duetwatch","gatepair","writegate","rate","rhythm","stagger","port","borrow","addressed","far","quarter","marked","outpost","remotegate","returnline","counted","remote","radial","pace","timed","switch","ripple","policy","handoff","counterflip","dualread","third","drive","bankroute","bankpoll","compose","outputs","travelpair","frontnor","gate8","beacon","live","twin","watchgate","couple","echo","edge","dual","pulses","router","paired","single","tiles","toffoli","actions","banks","address","coupled","sequence","tape"].includes(m)?k.toString(2).padStart(Math.log2(total),"0"):k;
    $("#c-state").innerHTML=Array.from({length:total},(_,k)=>`<option value="${k}">${label(k)}</option>`).join("");

    $("#c-state").value=String(s.state??0);
    $("#c-program").hidden=flip&&!extended;
    $("#c-program span").textContent=extended?options[m][2]:count?"Signs":m==="four"?"Dwell counts":"Program";
    $("#c-word").value=s.word;
    $("#c-after").hidden=!["zero","square"].includes(m);
    $("#c-future").value=s.future??"BP";
    $("#c-run").hidden=flip&&!extended;
    $("#c-flip").hidden=!flip||s.canFlip===false;
    $("#c-flip").textContent=s.flip?"Restore ordinary run":"Flip one cell";
    $("#c-flip").setAttribute("aria-pressed",String(!!s.flip));
    $("#c-error").textContent="";
    $("#c-caption").textContent=memory?storageCaption(s):extended?caption(s):count?
      `Input ${s.word.replaceAll("-","−")} · Starting just before tick ${s.tick}. Rewind for the full run. Use up to ${limits[m]} signs in this mode.`:
      flip?s.flip?`Diagnostic copy · One cell at site ${site(s.edit[1])} changes just after tick ${s.edit[0]}. The rest of the run follows Rule 30.`:
      "The left background repeats forever. This view shows the first few rounds. Try flipping one cell to check which later reads depend on it.":
      "Click a checkpoint to see its physical register. Purple marks the register and green marks the cells used for the value.";
    $("#c-live").hidden=!s.renew&&!s.listener&&!s.passes&&!rounds.has(s.mode)&&!s.quad&&!s.duet&&!s.writing&&!s.scanner&&!s.minus&&!s.meeting&&!s.digits&&!s.route&&!s.counts&&!s.flow&&!s.bank&&!s.samples&&!["sensor","schedule","adder"].includes(s.mode);
    $("#c-live").innerHTML=$("#c-live").hidden?"":livePanel(s);
    $(".bench",main).classList.toggle("long-input",["drain","repeater","flaglink","miss2","dyad","bitqueue","nandpair","scan110","fold110","atlas110","twice110","fold2","qbinary","qfour","qtrigger","qfree","qchord","qport","qflag","qreturn","reel","loopback","triplet","fourtag","station4","taglink","poll","rivet","scanmeter","thirteen","meter","recall85","plane","vote","cadence","exchange","repetition","pairfeed","forge","tripwire","wheel","holly","qduo","qneedle","qpocket","qstop","qmatch","qislands","qspruce","qreader","qalias","qpanel","qcut","qgrove","qduet","qmast","qrunway","qendless","qcanopy","qrestore","qfork","racorn","bwell","bchain2","rpair","qgrow","qlane","qretry","qseed","qspan","qfront","rdrum","rlive","btwist","btorch","qecho","qdock","qbeat","qgap","bocto","bquint","rrail","qcompare","qsplit","qpace","qdirect","qchild","qsync","qsum","qthree","bglimpse","bselect","bpair","balances","deck","glider","seam","mxprogram","ribbon","quadops","dfa","duetgates","duetloop","write","scanner","scanraw","fourpass","twopass","eqcounter","port","borrow","switch","transit","travelpair","sensor","echo","live","tasks","quick","twin","mini","target","supply"].includes(s.mode));
    $("#c-scans").hidden=!s.scans;
    $(".clock-tape",main).hidden=!!s.scans||!!s.passes;
    $("#c-events").innerHTML=s.events.map((e,i)=>`<button data-ct="${e.tick}" aria-label="${e.label}, tick ${e.tick}"><b>${e.id}</b><span></span></button>`).join("");
    $("#c-lessons").innerHTML=memory?storageLesson(s):extended?programLesson(s):count?countLesson(s):registerLesson(s,spec.latch);
    last=null;
  }

  function display(s,t){
    const i=s.index(t),e=s.events[i],next=s.events[i+1];
    if(!$("#c-live").hidden)updateLive($("#c-live"),s,t);
    if(s.scans)$("#c-scans").innerHTML=scanRows(s.scans,t);
    if(s.ruleWave)$("#c-rows").innerHTML=scanMonitor(s,t);
    if(last===e)return;
    last=e;
    if(s.ruleScan||s.ruleStrip)$("#c-rows").innerHTML=scanMonitor(s,t);
    $("#c-role").textContent=e.role;
    $("#c-inspect").textContent="Tick "+e.tick+" ↗";
    $("#c-value").textContent=e.value;
    $("#c-value").classList.toggle("long-value",e.value.length>6);
    $("#c-action").textContent=e.label;
    $("#c-width").textContent=e.raw.length===1?"1 cell":e.raw.length+" cells";
    $("#c-site").textContent="Site "+site(e.site);
    const grid=$("#c-bits");
    grid.style.setProperty("--columns",e.raw.length<=27?e.raw.length:e.raw.length<=40?20:e.raw.length<=80?20:46);

    grid.classList.toggle("c-large",e.raw.length>40);
    grid.setAttribute("aria-label",e.raw);
    grid.innerHTML=[...e.raw].map((b,k)=>`<i class="${b==="1"?"lit":""} ${e.taps.includes(k)?"tap":""}"
      title="Site ${site(e.site+k)} = ${b}">${e.raw.length<=20?b:""}</i>`).join("");
    $("#c-number").textContent=`Sample ${i+1} of ${s.events.length}`;
    $("#c-wait").textContent=i?"+"+(e.tick-s.events[i-1].tick)+" ticks":"";
    $("#c-info").textContent=e.info;
    $("#c-follow").textContent=next?`Next · ${next.label} ↗`:"Return to first sample ↗";
    for(const [j,b] of $$("#c-events button").entries()){
      b.setAttribute("aria-current",i===j?"step":"false");
      b.classList.toggle("past",j<i);
      $("span",b).textContent=j<=i?s.events[j].value:"·";
    }
  }
  const speed=s=>Math.max(extended?3:90,Math.round((s.end-s.lead)/11));
  setup(sim);
  player=new Player(sim,display,speed(sim));
  player.seek(params.has("t")?Number(params.get("t"))||0:sim.lead);
  if(!params.has("t")&&!reduceMotion.matches)player.play();

  function link() {
    const {mode,word,state,flip,future}=player.sim;
    const data={demo,mode};
    if(word)data.word=word;
    if(state!==undefined)data.state=state;
    if(future!==undefined)data.future=future;
    if(flip)data.flip=1;
    return navTo("circuits",{...data,t:player.tick});
  }
  function load(options,t=null,run=false) {
    try {
      const s=runSim(spec,options);
      setup(s);
      player.tps=speed(s);
      player.load(s,t??s.lead);
      history.replaceState(null,"",link());
      if(run&&!reduceMotion.matches)player.play();
    } catch(error) {
      $("#c-error").textContent=error.message;
    }
  }

  const form=()=>{
    const mode=$("#c-mode").value;
    return {mode,word:clean($("#c-word").value,mode),future:clean($("#c-future").value,""),
      state:+$("#c-state").value||0};
  };
  $("#share").onclick=()=>share(link());
  $("#c-mode").onchange=()=>load({mode:$("#c-mode").value});
  $("#c-form").onsubmit=e=>{e.preventDefault();load(form(),null,true);};
  $("#c-state").onchange=()=>{
    const s=player.sim,opts=form();
    // Compare the same stage despite the different warm-up times.
    const stage=s.ray&&opts.word===s.word?s.events[s.index(player.tick)].id:null;
    load({...opts,flip:s.canFlip===undefined&&s.flip},stage?0:player.tick);
    if(stage&&!$("#c-error").textContent){
      player.seek(player.sim.events.find(e=>e.id===stage)?.tick??0);
      history.replaceState(null,"",link());
    }
  };
  $("#c-flip").onclick=()=>{
    const s=player.sim;
    if(memory){
      load({...form(),flip:!s.flip});
      if(!$("#c-error").textContent)player.seek(player.sim.comparison);
      return;
    }
    load({...form(),flip:!s.flip},s.mode==="selector"?286:s.mode==="chain"?s.events[3].tick+78:
      s.mode==="forward"?312*Math.min(2,s.word.length/2):s.mode==="memory"?2688:3852);
  };
  $("#c-lessons").onchange=e=>{
    if(!e.target.matches("[data-flow]"))return;
    const field=id=>$("#c-lessons").querySelector('[data-flow="'+id+'"]')?.value;
    const word=["g","h","reuse"].map(field).filter(Boolean).join("/");
    load({mode:player.sim.mode,state:player.sim.state,word},0,true);
  };
  $("#c-lessons").onclick=e=>{
    const jump=e.target.closest("[data-revisit]");
    if(jump){player.seek(+jump.dataset.revisit);return;}
    const command=e.target.closest("[data-action-code]");
    if(command){load({...form(),word:command.dataset.actionCode},0,true);return;}
    const button=e.target.closest("[data-mask],[data-preset],[data-opcode]");
    if(!button)return;
    const s=player.sim;
    if(button.dataset.opcode) {
      load({mode:s.mode,state:s.state,word:button.dataset.opcode},player.tick);
      return;
    }
    const word=button.dataset.preset??(s.table^(1<<Number(button.dataset.mask))).toString(16).padStart(4,"0").toUpperCase();
    load({mode:"lookup",state:s.state,word});
  };
  $("#c-inspect").onclick=()=>{
    const {tick,site,taps}=last;
    player.seek(tick);
    player.inspect(tick,site+(taps[0]??0));
  };
  $("#c-rows").onclick=()=>{
    player.pause();
    const panel=$("#c-live");
    panel.scrollIntoView({block:"center"});
    (panel.querySelector('.rs-bits .now,[data-strip-row][aria-current="step"],[data-turn][aria-current="step"]')??panel.querySelector(".rs-bits button,[data-turn]"))?.focus({preventScroll:true});
  };
  $("#c-follow").onclick=()=>{
    const s=player.sim;
    player.seek(s.events[s.index(player.tick)+1]?.tick??0);
  };
  $("#c-live").oninput=e=>{
    if(e.target.id==="port-depth"){
      const n=Number(e.target.value),{m,request}=player.sim.signal.receiver;
      const chart=$("#c-live");
      e.target.style.setProperty("--pct",100*n/e.target.max+"%");
      if(m!==undefined)chart.querySelector("label[for=port-depth]").textContent="Block "+n;
      chart.querySelector("[data-depth-output]").textContent=m===undefined?n+" · first break at "+(25+13*n):
        "Site "+(533*n+19)+" · "+(request?"break at ":"high at ")+(77+1677*n);
      return;
    }
    if(e.target.id!=="span-misses")return;
    const n=Number(e.target.value);
    e.target.style.setProperty("--pct",100*n/1006+"%");
    $("#c-live").querySelector("[data-span-output]").textContent=n+" · first break at "+(11*n+32);
  };
  $("#c-live").onchange=e=>{
    if(e.target.id==="port-depth"){
      const {m,request}=player.sim.signal.receiver;
      const n=+e.target.value,word=m===undefined?String(n):n+"/"+Number(request);
      load({mode:"qport",word},m===undefined?25+13*n:77+1677*n);
      $("#c-live").querySelector("#port-depth")?.focus({preventScroll:true});
      return;
    }
    if(e.target.id!=="span-misses")return;
    const word=e.target.value;
    load({mode:"qchord",word},11*Number(word)+32);
    $("#c-live").querySelector("#span-misses")?.focus({preventScroll:true});
  };
  $("#c-live").onclick=e=>{
    const loop=e.target.closest("[data-loop-input]");
    if(loop){
      const {loopInput:word,loopAt}=loop.dataset;
      load({mode:player.sim.mode,word},Number(loopAt));
      $("#c-live").querySelector('[data-loop-input="'+word+'"]')?.focus({preventScroll:true});
      return;
    }
    const returnButton=e.target.closest("[data-return-choice]");
    if(returnButton){
      const {returnChoice:word,returnAt}=returnButton.dataset;
      load({mode:"qreturn",word},Number(returnAt));
      $("#c-live").querySelector('[data-return-choice="'+word+'"][data-return-at="'+returnAt+'"]')?.focus({preventScroll:true});
      return;
    }
    const flag=e.target.closest("[data-flag-choice]");
    if(flag){
      const {flagBit,flagChoice:word}=flag.dataset;
      const focus=flagBit===undefined?'[data-flag-choice="'+word+'"]':'[data-flag-bit="'+flagBit+'"]';
      load({mode:"qflag",word},1169);
      $("#c-live").querySelector(focus)?.focus({preventScroll:true});
      return;
    }
    const tape=e.target.closest("[data-tape]"),cell=e.target.closest("[data-direct-edit]");
    if(tape||cell){
      const {mode,signal:{receiver:{direct}}}=player.sim;
      const word=tape?tape.dataset.tape:direct.w+"/"+cell.dataset.directEdit;
      load({mode,word,flip:!!cell},0);
      if(!$("#c-error").textContent){
        const {receiver:{target},first}=player.sim.signal;
        player.seek(first??target);
        history.replaceState(null,"",link());
      }
      return;
    }
    const port=e.target.closest("[data-port]");
    if(port){
      const word=port.dataset.port;
      load({mode:"qport",word},word.includes("/")?77+1677*Number(word.split("/")[0]):25+13*Number(word));
      const chart=$("#c-live");
      (chart.querySelector('[data-port="'+word+'"]')??chart.querySelector("#port-depth"))?.focus({preventScroll:true});
      return;
    }
    const toggle=e.target.closest("[data-goal]");
    if(toggle){
      const word=[...player.sim.word],i=+toggle.dataset.goal;
      word[i]=word[i]==="1"?"0":"1";
      load({mode:"scanner",word:word.join("")},player.tick);
      $("#c-live").querySelector('[data-goal="'+i+'"]')?.focus({preventScroll:true});
      return;
    }
    const target=e.target.closest("[data-board]");
    if(target){
      const word=target.dataset.board;
      load({mode:"qchord",word},0);
      if(!$("#c-error").textContent){
        player.seek(player.sim.comparison);
        history.replaceState(null,"",link());
        const chart=$("#c-live");
        (chart.querySelector('[data-board="'+word+'"]')??chart.querySelector("#span-misses"))?.focus({preventScroll:true});
      }
      return;
    }
    const route=e.target.closest("[data-route]");
    if(route){
      const s=player.sim;
      return load({mode:s.mode,word:s.word,state:4*(+route.dataset.route)+(s.state&3)},player.tick);
    }
    const b=e.target.closest("[data-pass]");
    if(b?.dataset.gate)return load({mode:player.sim.mode,state:player.sim.state,word:b.dataset.gate},+b.dataset.pass);
    if(b)player.seek(+b.dataset.pass);
  };
  $("#c-events").onclick=e=>{
    const b=e.target.closest("[data-ct]");
    if(b)player.seek(+b.dataset.ct);
  };
  return player;
}
