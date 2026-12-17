import {researchPath} from "./research-links.mjs";
import {latchPanel,showLatch} from "./latch-view.mjs";
import {bobbin,unary,encode,example,examples,letters,meanings,positions,source,receiver,seenAt,loopLogic} from "./bobbin-machine.mjs";
import {readerPanel,readerView} from "./reader-view.mjs";
import {INPUTS,GATES} from "./engine.mjs";
import {record,decodeX,trackTable,trackRounds,commandWindow,reports,retryCone} from "./track-engine.mjs";
import {programMenu,exampleModes,fixedView,direct,readerKey,fixedLink} from "./fixed-view.mjs";
import {programPanel,ruleMonitor,showRules,liveStrip,showQueue,linkProgram} from "./program-view.mjs";
import {tagOrbit} from "./program-orbit.mjs";
import {icon} from "./player.mjs";

const home="https://github.com/skryl/rule30/blob/main/";
const proof=(file,text)=>`<a class="source" href="${home}${researchPath(file)}">${text} →</a>`;
const num=n=>n.toLocaleString("en-US");
const clamp=(v,m)=>Math.max(0,Math.min(Math.trunc(+v)||0,m));
const jumps=(dates,mode="k")=>dates.map(([i,s])=>`<button data-b${mode}="${i}">${s}</button>`).join("");
const values=bits=>bits.length>15?bits.slice(0,8).join(" ")+" … "+bits.slice(-4).join(" "):bits.join(" ");
export function transport(prefix,unit){
  const control=(id,which,label,cls="icon")=>`<button type="button" class="${cls}" id="${prefix}-${id}" aria-label="${label}" title="${label}">${icon(which,17)}</button>`;
  return `<div class="bb-controls">
    ${control("reset","restart","Reset "+unit)}
    ${control("back","back","Previous "+unit)}
    ${control("play","play","Play by "+unit,"play")}
    ${control("step","step","Next "+unit)}
    <input type="range" min="0" id="${prefix}-range" aria-label="Seek by ${unit}">
    <label>${unit}<input type="number" min="0" id="${prefix}-number"></label>
    <select id="${prefix}-rate" aria-label="Speed in ${unit}s per second">${(prefix!=="ca"&&prefix!=="pop"?[1,2,5,20,100]:[4,16,60,180]).map((n,i)=>`<option value="${n}" ${i===1?"selected":""}>${n}/s</option>`).join("")}</select>
  </div>`;
}

function layout(alt){
  const menu=examples.filter(e=>!!e[5]===alt);
  const presets=(alt?menu:[...menu.slice(0,3),example("loop00")]).map(([id,title,desc])=>`<button data-example="${id}" title="${desc}">${title}</button>`).join("");



  return `<div class="bb">
  <section class="card bb-program">
    ${exampleModes(alt,false)}
    <div class="bb-filter">
      ${programMenu(alt)}
      <div class="bb-options">${presets}</div>
      <form id="bb-input">
        <label for="bb-bits">Initial bits</label>
        <input type="text" maxlength="512" inputmode="numeric" pattern="[01]*" title="Up to 512 zeros and ones" id="bb-bits" autocomplete="off" spellcheck="false">
        <label hidden class="track-p">P <input id="bb-payload" title="1 to 16 bits" disabled required maxlength="16" inputmode="numeric" pattern="[01]{1,16}"></label>
        <button class="outline" type="submit">Load</button>
      </form>
    </div>
    <p id="bb-intent"></p>
    <p class="run-method"><strong>External queue.</strong> Rule 30 repeats the input and rule bits on moving tiles. The reader stores their addresses and decides what to append and when to stop.</p>
    ${programPanel(ruleMonitor)}
    ${liveStrip}
    <details class="run-inspect"><summary>Inspect the Rule 30 reads for this command</summary>${readerPanel("tag")}</details>
    ${latchPanel()}
    <section id="bb-track" hidden>
      <div class="bb-head"><h3>Two sweeps per round</h3><b id="track-stage"></b></div>
      <div id="track-word"></div>
      <div class="bb-options" id="track-jump"></div>
      <details><summary>Why eight rules are enough</summary>
        <p>Each input bit becomes one X record. X₀ is 10000000 and X₁ is 01000000. The first sweep writes Y₀ (00100000) or Y₁ (00010000) followed by four zeros Z. At phase 5 a one writes one Y for every bit of P, then Z.</p>
        <p>Each Z shifts the instruction by half a turn. The second sweep keeps alternate groups. Start at phase 0 for even positions and phase 4 for odd positions, counting from zero. An odd length switches the starting phase for the next round. A single record starting at phase 4 drains.</p>
        <p>A much larger P can encode every instruction of a two-counter program. Compiling one interpreter fixes all eight rules. Its initial queue holds the program and the data. The step-by-step view stores the queue externally. A separate test uses the current row and an external computation to verify a proposed history.</p>
        <div class="bb-links">${proof("DOUBLE_RELAY_BOBBIN_TRACK","Eight-rule compiler")}<a class="source" href="#simulator?computer=universal">Try a counter program →</a></div>
      </details>
    </section>
    <section id="bb-logic" hidden>
      <div class="bb-head"><h3>Which gate is at the head?</h3><b id="bb-gate"></b></div>
      <div id="bb-inputs" class="bb-options"></div>
      <div id="bb-gates" class="bb-options"></div>
      <p>Each input pair runs on a separate copy of the same five-rule program. Compare their front bits at the selected command. Each button jumps to the first matching command from 340 onward, after two full periods of the 00 loop. The simple computer uses the same hex codes. Here the output is sampled at a chosen time.</p>
    </section>
    <div class="bb-grid">
      <div class="bb-queue">
        <div class="bb-head"><h3>01 · Tag queue</h3><b id="bb-outcome"></b></div>
        <div class="bb-lane">
          <div class="bb-title"><span id="bb-command"></span><span id="bb-tail"></span></div>
          <div class="bb-stream" id="bb-before"></div>
          <div class="bb-hop">
            <div id="bb-step"></div><div id="bb-add"></div>
          </div>
          <div class="bb-stream" id="bb-after"></div>
          <div class="bb-title"><span id="bb-next"></span><span>Tail →</span></div>
        </div>
        <div class="bb-legend">
          <span>Head</span><span>Previously written</span><span>New write</span>
        </div>
        <div id="bb-action"></div>
        ${transport("tag","Command")}
        <div class="bb-options bb-seek" id="bb-markers"></div>
        <section id="bb-signal" hidden>
          <div class="bb-head"><h3>Three-high halt test</h3><b id="bb-report"></b></div>
          <p>Read the current head and the bits 10 and 20 commands earlier. Three ones predict a halt.</p>
          <div id="bb-window" role="img"></div>
          <div id="bb-dates"></div>
          <p id="bb-fired"></p>
          <div class="bb-options">
            <button data-trial="00000">Halt · 00000</button>
            <button data-trial="00100">Loop · 00100</button>
            <button id="bb-find">Next hit →</button>
          </div>
          <details>
            <summary>Does Rule 30 see the same signal?</summary>
            <p>This window follows the tag queue. A hit guarantees eventual exhaustion for any nonempty P and any starting word here. Every halt of the compiled two-counter programs gives a hit. Short custom examples may empty without one.</p>
            <p>A different queue encoding can take different numbers of ticks for ten commands. The simpler tile reader shown here uses 17 ticks per command and stores the queue of addresses outside Rule 30. A fixed alarm needs that timing to come from Rule 30 itself.</p>
            <p>The old five-phase sender emits 0110 on empty returns. Try the same four sites on the standard eight-phase Rule 30 encoding. The program header alone produces 0110 by tick 2, even for an infinite loop. Here is the exact part of the grid that determines those cells.</p>
            <div id="bb-cone" role="img" aria-label="Rule 30 sites 4–7 show 1010, 0010, and 0110 at ticks 0, 1 and 2."></div>
            <div class="bb-links">${proof("DOUBLE_RELAY_BOBBIN_TRACK_THREE","Three-high proof")}${proof("TRACK_RETRY","Why 0110 fails")}${proof("FORWARD_LOOM_SPUR","One bit per command")}</div>
          </details>
        </section>
      </div>
      <div class="bb-table">
        <div class="bb-head"><h3>02 · Instruction table</h3><b id="bb-mod"></b></div>
        <p id="bb-role" hidden></p>
        <table aria-label="Cyclic tag rule table"><thead><tr><th>Phase</th><th>On 1, append</th><th>New highs</th></tr></thead>
          <tbody id="bb-rules"></tbody></table>
        <p>On <code>0</code> write nothing. Advance one phase after either bit. Only an empty queue stops the program.<span id="bb-help"></span></p>
        <div class="bb-head"><h3>03 · High positions</h3><b id="bb-q"></b></div>
        <div id="bb-highs"></div>
        <div class="bb-more"><button id="bb-skip" class="plain">Next high →</button><span id="bb-count"></span></div>
      </div>
    </div>
    <details id="bb-math"><summary>How can positions replace every zero in the queue?</summary>
      <p>Number the slots from zero, including those already consumed. Each small number under a bit is its position modulo the table length. A high is the only bit that can produce more data. Keep just its phase and the position q where the next write starts. The new high positions in the table update as q changes.</p>
      ${alt?'<p>The four-letter preset uses phases 0–3 to write a word and phases 4–7 to skip a letter. Each letter is four bits long. Its high position gives its value, from A = 1000 through D = 0001.</p>':
      '<p>Rule 3 writes a single zero. That changes q by one and alters all later writes. Phase 4 creates two highs. These two operations let a queue change alignment and grow. An empty list of highs means the remaining zeros will drain.</p>'}
      <div class="bb-links">${proof("FORWARD_LOOM_BOBBIN_FIFO","Position proof")}</div>
    </details>
  </section>
  <section class="card bb-clock" id="bb-clock">
    <div class="bb-head"><h2>Does the clock hear the halt?</h2><span class="light">Rule 30 · ordinary ticks</span></div>
    <p>This is a separate Rule 30 installation. Start a clock with the same initial queue. Watch for two lows in a row at site 2. The tick controls are independent of the tag commands above.</p>
    <div class="bb-grid">
      <div class="bb-space">
        <div class="bb-track"><span>2 · Clock</span><span>9</span><span>22<b> · Station</b></span><span>30–35<b> · Packet</b></span><span>41</span></div>
        <canvas id="bb-orbit" role="img" aria-label="Rule 30 grid, with time increasing downwards"></canvas>
        <div class="bb-track-foot"><span id="bb-range"></span><span>Sites −2 to 44</span></div>
        ${transport("ca","Tick")}
      </div>
      <div class="bb-details">
        <h3>Site 2 · most recent 16 ticks</h3><div id="bb-trace"></div>
        <div id="bb-alarm"></div>
        <div class="bb-options bb-seek" id="bb-landings"></div>
        <p id="bb-event"></p>
        <div id="bb-agreement"></div>
      </div>
    </div>
    <details><summary>Why does a real clock still give false alarms?</summary>
      <p>Rule 30 builds a second station at tick 29. On X0, four packets miss before one lands. On Y0, a shield forms at tick 38 and the clock keeps going forever.
      Remove the final zero from X0. The resulting X input never empties, yet its clock breaks at tick 402. The stationary alarm needs a sender that excludes unrelated activity for the entire run.</p>
      <p>The initial patch stores the positions of the highs and q. It starts at site 9 between a period-143 left tail and blank right tail. Each tick updates every cell by left XOR (center OR right). No data from later tag commands enter this grid. A packet occupies sites 30–35 one tick before it completes.</p>
      <div class="bb-links">${proof("FLARE_BOBBIN","Initial row and counterexample")}${proof("FLARE_BOBBIN_SINGLE","X0 and Y0 proof")}</div>
    </details>
  </section>
  <section class="card bb-scope">
    <h2>How far does the program go?</h2>
    ${alt?`<p>A, B, C and D each contain a single high. Each round writes according to the first letter and discards two letters if possible. Try AABD and AAAABD to see one program both shrink and grow.</p>
    <p>Expansion and Collatz use two different tables. Both process n copies of P in 16n commands. Expansion grows forever and never settles into a repeating pattern of even and odd choices. The Collatz preset keeps running at 1.</p>
    <p>These are source steps. The reader appends references to moving tiles. The tiles retain their original encoded bits. The instruction pointer cycles through eight rules. The queue can grow without a fixed size limit.</p>`:
    `<p>The five-rule cyclic tag system can evaluate any finite NAND circuit. Each input and gate writes 10000 for false or 00100 for true. An external reader can find all those answers on one Rule 30 run. Try the 77-record XOR example to see a NAND result change whether the tag queue empties.</p>
    <p>Try Loop 00 for a repeating program. It refreshes the original input slots. Reusing those slots with new independent data on every cycle remains open.</p>`}
    <p>${alt?"<strong>The eight-rule source is programmable.</strong> A separate eight-rule table can represent any two-counter program. Its Rule 30 reader uses the width to propose and verify a computation history. Whether Rule 30 can carry out a universal computation on its own remains open.":"<strong>The five-rule compiler is still an open question.</strong> We can trace repeated writes and detect halting on restricted inputs."} <a class="source" href="#proof?route=tags">Compare the approaches →</a></p>
    <div class="bb-links">${proof("FORWARD_LOOM_BOBBIN_CIRCUIT","Circuit proof")}${proof("FORWARD_LOOM_BOBBIN_CHAIN","XOR run")}${proof("FORWARD_LOOM_BOBBIN_ROTOR","125-bit active loop")}${proof("TAG_EIGHT","Eight phases")}${proof("DOUBLE_RELAY_BOBBIN_EIGHT","Expansion and Collatz")}
      <a class="source" href="#proof?lab=alarm">Test the halt detector →</a>
    </div>
  </section></div>`;
}

// For a long queue, keep both ends of each row visible.
export function lane(word,from,m,initial,written,head){
  if(!word.length)return '<span class="bb-empty">Empty</span>';
  const count=word.length,side=8;
  const part=(lo,hi)=>[...word.slice(lo,hi)].map((b,j)=>{
    const pos=lo+j+from,kind=head&&pos===from?"front":pos>=written?"added":pos>=initial?"born":"";
    return `<div class="bb-bit ${kind}" title="Slot ${pos} · phase ${pos%m}"><b>${b}</b><small>${pos%m}</small></div>`;
  }).join("");
  return count<=2*side+1?part(0,count):part(0,side)+`<span class="bb-snip">+${count-2*side}</span>`+part(count-side,count);
}

export function controls($,prefix,move,onPlay){
  const item=id=>$("#"+prefix+"-"+id),range=item("range"),field=item("number"),play=item("play");
  let k=0,end=0,frame=0;
  function pause(){
    cancelAnimationFrame(frame);
    frame=0;
    play.innerHTML=icon("play",17);
    play.title="Play";
    play.setAttribute("aria-label","Play "+(prefix==="ca"?"Rule 30":prefix==="cm"?"counter program":"tag queue"));
  }
  function set(v){
    k=clamp(v,end);
    range.value=field.value=k;
    range.style.setProperty("--pct",(end?100*k/end:0)+"%");
    item("step").disabled=k===end;
    item("back").disabled=item("reset").disabled=k===0;
    play.disabled=end===0;
    if(k===end)pause();
    move(k);
  }
  function jump(v){pause();set(v);}
  item("reset").onclick=()=>jump(0);
  item("back").onclick=()=>jump(k-1);
  item("step").onclick=()=>jump(k+1);
  range.oninput=()=>jump(+range.value);
  field.onchange=()=>jump(+field.value);
  play.onclick=()=>{
    if(frame)return pause();
    onPlay();
    if(k===end)set(0);
    play.innerHTML=icon("pause",17);
    play.title="Pause";
    play.setAttribute("aria-label","Pause");
    let prev=performance.now(),credit=0;
    function update(now){
      credit+=Math.min(now-prev,200)*Number(item("rate").value)/1000;prev=now;
      if(credit>=1){const d=Math.floor(credit);credit-=d;set(k+d);}
      if(k<end)frame=requestAnimationFrame(update);
    }
    frame=requestAnimationFrame(update);
  };
  return {jump,pause,start(v,max){
    end=max;range.max=field.max=end;jump(v);
  },get value(){return k;}};
}

function showWindow($,f,k){
  const {bits,taps,last,start,hit}=commandWindow(f,k);
  const prior=f.hits.findLast(i=>i<=last);
  const following=f.hits.find(i=>i>last);
  const count=taps.filter(b=>b==="1").length;
  $("#bb-report").textContent=hit?"Hit · "+num(last):count+" / 3 highs";
  const row=$("#bb-window");
  row.dataset.hit=hit;
  row.innerHTML=bits.map((b,i)=>
    `<span class="${i%10===0?"tap":""} ${b==="1"?"high":""}" title="${b?"Command "+(start+i):"Before start"}">${b||"·"}</span>`).join("");
  row.setAttribute("aria-label",taps.map((b,i)=>b?`Command ${start+10*i} reads ${b}`:"Before start").join(". "));
  $("#bb-dates").innerHTML=[start,start+10,last].map(i=>`<span>${i<0?"—":"#"+num(i)}</span>`).join("");
  const seen=prior==null?"":`Hit at ${num(prior-20)}, ${num(prior-10)} and ${num(prior)}. `;

  $("#bb-fired").textContent=seen+(seen?
    f.halted?`The queue empties at command ${num(f.end)}.`:"The queue will eventually empty.":
    f.halted&&k===f.end?"Empty. This example finishes without a hit.":
    f.cycle&&f.hits.length===0?`No hit. The same queue and phase recur after ${num(f.cycle[1]-f.cycle[0])} commands.`:
    "No hit yet. A dot marks a command before the start.");
  const button=$("#bb-find");
  button.disabled=!f.hits.length;
  button.textContent=following!=null?"Next hit →":f.hits.length?"First hit":"No hits in replay";
  button.dataset.bk=following??f.hits[0]??0;
}

function roles(id,math){
  if(id==="latch")return ["Write Y₀","Write Y₁","Keep 0","Keep 1","Return 0","Expand and return 0","Drop 0","Drop 1"];
  if(id==="track")return ["Write Y₀","Write Y₁","Keep 0","Keep 1","Write Y₀","Expand P","Drop 0","Drop 1"];
  if(math)return ["Write W","Write U","Count U","Count V","No write","Write V","Count U","No write"];
  return ["Read A","Read B","Read C","Read D","Drop A","Drop B","Drop C","Drop D"];
}


function displayTrack($,f,k){
  showWindow($,f,k);
  const i=f.rounds.findLastIndex(r=>r.k<=k),r=f.rounds[i];
  const final=!r||k===r.end;
  $("#track-stage").textContent=final?"Halted":"Round "+(i+1)+(k<r.mid?" · write Y records":" · select X records");
  if(final){
    $("#track-word").textContent="The binary queue is empty.";
    $("#track-jump").innerHTML=jumps([[0,"Start"]]);
    return;
  }
  const trim=s=>s.length>40?s.slice(0,38)+"…":s||"∅";
  const input=[...trim(r.word)].map((b,j)=>j%2===r.half&&b!=="…"?`<b>${b}</b>`:b).join("");
  $("#track-word").innerHTML=`<div><small>Start · phase ${4*r.half}</small><code>${input}</code></div>
    <div><small>Keep ${r.half?"odd":"even"} positions</small><code>${trim(r.selected)}</code></div>
    <div><small>${r.half?"Replace 1 with P":"Next word"} · ${r.out.length} bits</small><code>${trim(r.out)}</code></div>`;
  $("#track-jump").innerHTML=jumps([[r.k,"Start of round"],[r.mid,"Second sweep"],[r.end,r.out?"Next round":"Empty"]].filter(([t])=>t<=f.end));
}

function display($,id,f,k){
  const a=f.at(k),m=f.rules.length,isEight=m===8;
  const math=isEight&&f.rules[5]==="0001";
  const live=!!a.head,head=+a.head,after=a.data.slice(1)+a.append;
  const label=!live?"Halted":k===f.end?"Replay limit":f.cycle&&k>=f.cycle[1]?"Repeating":"Running";
  $("#bb-outcome").textContent=label;
  $("#bb-command").textContent=live?"Command "+num(k)+" · head":"Empty after "+num(k);
  $("#bb-tail").textContent=num(a.data.length)+(a.data.length===1?" bit":" bits");
  $("#bb-before").innerHTML=lane(a.data,k,m,f.word.length,a.tail,true);
  $("#bb-after").innerHTML=live?lane(after,k+1,m,f.word.length,a.tail,false):'<span class="bb-empty">No further writes</span>';
  $("#bb-step").textContent=live?"↓ Pop "+a.head:"No head";
  $("#bb-add").textContent=a.append?"Append "+a.append+" ↓":"No write";
  $("#bb-next").textContent=live?"After command "+num(k):"Stopped";
  $("#bb-mod").textContent=m+" phases";
  const ops=isEight?roles(id,math):null;
  $("#bb-rules").innerHTML=f.rules.map((r,i)=>{
    const phases=values(positions(a.q,r,m));
    const name=math||id==="latch"?"":id==="track"?["Y₀ Z","Y₁ Z","X₀","X₁","Y₀ Z","Y(P) Z"][i]:isEight?i<4?letters(r):"":meanings[i];
    const tag=ops?'<small class="bb-op">'+ops[i]+'</small>':"";
    return `<tr class="${live&&a.phase===i?"bb-now":""}">
      <td>${i}${live&&a.phase===i?" ←":""}${tag}</td>
      <td>${math&&r.length>=8?"P × "+r.length/8:r||"∅"}${name&&name!=="0"?` <small>${name}</small>`:""}</td>
      <td>${phases||"—"}</td></tr>`;
  }).join("");
  $("#bb-q").textContent="q = "+a.q+(a.next!==a.q?" → "+a.next:"");
  $("#bb-highs").innerHTML=a.residues.length?
    `<b>${a.residues[0]}</b> ${values(a.residues.slice(1))}`:"No highs left";
  $("#bb-count").textContent=a.residues.length+" high"+(a.residues.length===1?"":"s");
  const target=a.active.find(i=>i>k)??(a.newHighs.length?a.tail+a.append.indexOf("1"):null);
  $("#bb-skip").disabled=target===null||target>f.end;
  $("#bb-skip").dataset.bk=target??f.end;
  const hint=!live?"The source has stopped. Rule 30 can keep evolving.":
    a.parent!=null?`This ${a.head} was written at command ${num(a.parent)}. `:
    "This "+a.head+" came from the initial word. ";
  let comment=!live?"":!head?"Skip this phase.":a.newHighs.length?
    "The next write puts "+(a.newHighs.length===1?"a high":"highs")+" in phase"+(a.newHighs.length===1?" ":"s ")+a.newHighs.join(" and ")+".":
    a.append?"One zero shifts every later write.":isEight?
      ops[a.phase]+". Consume the high, append nothing and advance the phase.":"The selected entry is empty.";
  if(live&&math&&k%8===0&&/^(10000000)+$/.test(a.data))comment="Records at this boundary · "+(a.data.length/8)+" × P";
  if(id==="track")displayTrack($,f,k);
  else if(id==="latch"){
    showLatch($,f,k);
    if(a.phase===0&&a.data==="10000000")comment="Terminal cycle. This same queue and phase will return in 40 commands.";
  }
  else if(live&&isEight&&!math&&k%8===0)comment="Letters at this boundary · "+letters(a.data);
  if(k===f.end&&live)comment="Replay limit reached. This alone cannot prove survival.";
  $("#bb-action").textContent=hint+comment;
  $("#bb-markers").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.bk===k));
}

const timeline=[
  [0,"Input","The initial bit is at site 41. Compare X0 and Y0 to see it change."],
  [29,"Build","The new station at site 22 is ready."],
  [38,"Gate","The gate opens on X0. A permanent shield forms here on Y0."],
  [354,"Miss 1"],[475,"Miss 2"],[1080,"Miss 3"],[1135,"Miss 4"],
  [1291,"Send 5","The six orange cells spell 111101. This copy will arrive in the receptive phase."],
  [1292,"Catch","The station at 22 catches the fifth copy."],
  [1318,"Return","The station at 9 receives the returning signal."],
  [1348,"Break","The second low at site 2 confirms the break."],
  [1349,"Row","Sites −2 through 1 read 0011 on the same row."]
];

function clockDisplay($,r,word,t){
  const {sim,alarm}=r;
  const canvas=$("#bb-orbit"),ctx=canvas.getContext("2d");
  const step=24,rows=16;
  if(canvas.width!==47*step){canvas.width=47*step;canvas.height=rows*step;}
  const first=Math.max(0,t-rows+1);
  ctx.fillStyle="#080f15";ctx.fillRect(0,0,canvas.width,canvas.height);
  for(let i=first;i<=t;i++){
    const y=(i-first)*step;
    for(let x=-2;x<=44;x++){
      const high=sim.cell(i,x);
      const bg=x===2?["#3a5926","#b2ff69"]:x===9||x===22?["#184c4a","#59e5d5"]:
        x>=30&&x<=35?["#573321","#ffb567"]:x===41&&i===0?["#554264","#d8aaff"]:["#16232f","#aabcc7"];
      ctx.fillStyle=bg[high];
      const left=(x+2)*step;
      ctx.fillRect(left+1,y+1,step-2,step-2);
      if(x===2||x>=30&&x<=35||x===41&&i===0){
        ctx.fillStyle=high?"#071418":"#f7f7f7";
        ctx.font="17px Plex,monospace";
        ctx.fillText(high,left+7,y+18);
      }
    }
    if(i===t){ctx.lineWidth=2;ctx.strokeStyle="#e9f3fa";ctx.strokeRect(1,y+1,canvas.width-2,step-2);}
  }
  const bits=sim.trace.slice(first,t+1);
  $("#bb-trace").innerHTML=Array.from(bits,(v,i)=>
    `<span class="${v?"high":""} ${alarm!==null&&[alarm,alarm-1].includes(first+i)?"hit":""}">${v}</span>`).join("");
  $("#bb-alarm").textContent=alarm!==null&&t>=alarm?"First double low · tick "+num(alarm):"No double low through "+num(t);
  $("#bb-range").textContent="Ticks "+num(first)+" – "+num(t)+" ↓";
  const event=word===example("x0")[3]&&timeline.find(e=>e[0]===t);
  $("#bb-event").textContent=event?(event[2]||"The six highlighted cells spell 111101. The packet arrives one tick later in the wrong phase."):
    `Sites 30–35 read ${sim.read(t,30,6)}. Sites −2 to 1 read ${sim.read(t,-2,4)}.`;
  $("#bb-landings").querySelectorAll("button").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.bt===t));
}

function explain($,f,r,which){
  const {word,cycle,halted}=f,{alarm}=r;
  const x0=word===example("x0")[3],y0=word===example("y0")[3];
  const forever=!!cycle||["xor00","xor11","loop01"].includes(which);
  $("#bb-landings").innerHTML=jumps(x0?timeline:
    [[0,"Start"],[29,"Station"],[38,"Gate"],...(alarm!==null?[[alarm,"First 00"]]:[]),[r.sim.end,"Last tick"]],"t");
  const reason=cycle?`The same phase and tape recur at commands ${cycle[0]} and ${cycle[1]}. `:"";
  const status=$("#bb-agreement");
  status.classList.toggle("bad",(forever&&alarm!==null)||word===example("yyx")[3]);
  status.textContent=word===example("yyx")[3]?"Missed halt. The source empties at command 54. The first two Y records force a permanent shield on this installation.":x0?"Verified on X0. Four packet attempts miss. The fifth breaks the clock after the queue of highs has drained.":
    y0?"Verified on Y0. The source repeats. Lean proves that the shield keeps the clock running forever.":
    forever&&alarm!==null?`False alarm at tick ${alarm}. ${reason}The source runs forever.`:
    halted?`The source empties after ${f.end} commands. ${alarm===null?"No signal in this finite window.":"A signal in this window alone does not establish a general detector."}`:
    reason+"This preview checks only the first "+num(r.sim.end)+" ticks of the receiver.";
}

export function bobbinView(ui){
  const {main,params,share,navTo,shareButton,intro,computer}=ui;
  const $=id=>main.querySelector(id),alt=computer==="eight";
  const requested=params.get("run")??(alt?"a2":"x0");
  if(direct(alt,requested)&&params.get("view")!=="reader"&&(!params.has("k")||!example(requested)))
    return fixedView(ui,requested);
  main.innerHTML=intro("","",'<a class="plain" href="#proof?route=tags">Universality</a>'+shareButton)+layout(alt);
  const reader=readerView(main,"tag",k=>cmd.jump(k));
  const bits=$("#bb-bits"),choice=$("#bb-choice");
  const cmd=controls($,"tag",k=>{
    playback.sync(k);
    display($,which,f,k);
    const q=f.at(k);
    showRules(main,f.rules,q,true);
    showQueue(main,q,"Command "+num(k)+" · "+(!q.head?"The queue is empty.":k===f.end?"Replay limit reached.":
      "Pop "+q.head+". "+(q.append?"Append "+num(q.append.length)+" bits.":"Append nothing.")+" Next phase "+(q.phase+1)%f.rules.length+"."));
    $("#run-rules").querySelectorAll("button").forEach((b,i)=>{
      const next=k+(i-q.phase+f.rules.length)%f.rules.length;
      const target=next<f.end?next:i;
      b.disabled=target>=f.end;
      b.onclick=()=>cmd.jump(target);
    });
    reader.show(f.reader.observe(k,q.data.length),k,f.end,
      q.data.length?`Phase ${q.phase} · read ${q.head}. ${q.append?"Append "+num(q.append.length)+" bits.":"Append nothing."} Queue length ${num(q.data.length)}.`:
        "Queue empty. The external reader stops. The idle tile keeps evolving.");
    if(!which.startsWith("loop"))return;
    const ab=which.slice(4),out=logic.heads(k);
    const gate=out.length===4?GATES[logic.opcode(k)]:null;
    $("#bb-gate").textContent=gate?gate.name+" · command "+num(k):"Input 11 has halted";
    $("#bb-inputs").innerHTML=INPUTS.map((bits,i)=>
      `<button data-loop-pair="${bits}" aria-pressed="${ab===bits}">${bits} → ${out[i]||"∅"}</button>`).join("");
    $("#bb-gates").querySelectorAll("button").forEach((b,i)=>b.setAttribute("aria-pressed",GATES[i]===gate));
  },()=>ticks.pause());
  const ticks=controls($,"ca",t=>clockDisplay($,r,f.word,t),()=>cmd.pause());
  const playback=linkProgram(main,cmd,()=>{ticks.pause();reader.pause();});
  let f,r,which,logic,initialTick=params.get("tick");
  const defaults=["A","CA","BD","DDD"];
  $("#bb-intent").insertAdjacentHTML("beforebegin",`<form id="bb-table-edit" hidden>
    ${[..."ABCD"].map(c=>`<label>${c} → <input maxlength="8" pattern="[ABCDabcd]*" data-letter="${c}" placeholder="ε"></label>`).join("")}
    <button class="outline">Apply instructions</button>
  </form>`);
  const editor=$("#bb-table-edit"),slots=[...editor.querySelectorAll("input")];
  const payload=$("#bb-payload");
  function start(id,custom,k=0,t,table=defaults,P="1011"){
    const preset=example(id),math=id==="grow"||id==="collatz";
    const word=custom??preset[3];
    const track=id==="track",latch=id==="latch";
    $("#bb-latch").hidden=!latch;
    $("#bb-role").hidden=!alt;
    $("#bb-role").textContent=latch?"The latch keeps a zero record in circulation. After terminal entry, the queue returns to that record every 40 commands.":track?
      "Phases 0, 1, 4 and 5 write groups. Phases 2 and 3 keep selected bits. Phases 6 and 7 drop the others.":
      math?"A high first writes W. The next pass alternates U and V. Their phases determine how many copies of P return.":
      "Each letter takes four commands. Phases 0–3 use the first letter of a pair. Phases 4–7 consume the second without copying it.";
    $("#bb-help").textContent=alt?" The symbol ∅ means no write.":"";
    $("#bb-signal").hidden=!track;
    const rules=track?trackTable(P):math||latch?preset[5]:alt?[...table.map(encode),"","","",""]:bobbin;
    payload.value=P;
    payload.disabled=payload.parentNode.hidden=$("#bb-track").hidden=!track;
    const active=id.startsWith("loop");
    $("#bb-logic").hidden=!active;
    if(active&&!logic){
      logic=loopLogic();
      $("#bb-gates").innerHTML=GATES.map((g,i)=>
        `<button data-bk="${logic.first[i]}" title="${g.name} · command ${logic.first[i]}" aria-label="${g.name} · command ${logic.first[i]}">${g.hex}</button>`).join("");
    }
    f=active?logic.runs[INPUTS.indexOf(id.slice(4))]:source(word,rules);
    which=id;
    choice.value=readerKey(alt,id);
    bits.form.querySelector("label").textContent=math?"Initial n":alt?"Letters":"Initial bits";
    editor.hidden=!alt||math||track||latch;
    slots.forEach((field,i)=>field.value=table[i]);
    bits.value=math?word.length/8:alt?letters(word):word;
    bits.pattern=math?"[1-9]|[1-5][0-9]|6[0-4]":alt?"[ABCDabcd]*":"[01]*";
    bits.title=math?"Enter a count from 1 to 64":alt?"Use the letters A to D":"Up to 512 zeros and ones";
    bits.maxLength=math?2:alt?128:512;
    bits.inputMode=alt&&!math?"text":"numeric";
    const standard=preset&&word===preset[3]&&(!alt||math||(track?P==="1011":table.join()===defaults.join()));
    $("#bb-intent").textContent=math?"P = 10000000. "+preset[4]:standard?preset[4]:
      alt?"Set the four appendants above. Leave a box empty to append nothing. Letters A to D encode the four high positions.":
        "Custom five-rule input. Try appending a zero to change the write position.";
    main.querySelectorAll("[data-example]").forEach(b=>b.setAttribute("aria-pressed",standard&&b.dataset.example===which));
    let dates=standard&&seenAt[which]||[[0,"Start"],...(f.halted?[[f.end,"Empty"]]:
      f.cycle?[[f.cycle[1],"Repeated tape"]]:[[f.end,"Replay limit"]])];
    if(active)dates=[[0,"Start"],[170,"One cycle"],[357,"NAND"],[360,"AND"],[364,"XOR"],
      ...f.halted?[[f.end,"Empty"]]:[]];
    if(latch){
      bits.form.querySelector("label").textContent="Word";
      bits.value=decodeX(word);
      bits.pattern="[01]{5}";
      bits.maxLength=5;
      bits.inputMode="numeric";
      bits.title="Enter five binary digits";
      $("#bb-intent").textContent=preset[4];
      $("#bb-latch").querySelectorAll("[data-latch]").forEach(b=>
        b.setAttribute("aria-pressed",b.dataset.latch===bits.value));
      dates=[[0,"Start"],[190,"190"],[200,"200"],[201,"Late start"],[220,"220"],[240,"240"],[260,"260"],[392,"392"]];
    }
    if(track){
      bits.form.querySelector("label").textContent="Word";
      bits.value=decodeX(word);
      bits.pattern="[01]{0,64}";
      bits.maxLength=64;
      bits.inputMode="numeric";
      bits.title="Enter up to 64 binary digits";
      $("#bb-intent").textContent=preset[4];
      f.payload=P;
      f.rounds=trackRounds(P,f);
      f.hits=reports(f);
      $("#bb-cone").innerHTML=retryCone(P).map((row,t)=>
        `<div>Tick ${t}<code>${row.map((bit,i)=>i>=2-t&&i<6-t?`<b>${bit}</b>`:`<span>${bit}</span>`).join("")}</code></div>`).join("");
      $("#bb-signal").querySelectorAll("[data-trial]").forEach(b=>
        b.setAttribute("aria-pressed",P==="00100"&&record(b.dataset.trial)===word));
      dates=f.rounds.slice(0,8).map((r,i)=>[r.k,"R"+(i+1)]);
      if(f.halted)dates.push([f.end,"Empty"]);
    }
    if(math){
      dates=[];
      for(let n=word.length/8,j=0;j<=f.end&&dates.length<9;){
        dates.push([j,n+" P"]);
        j+=16*n;
        n=n%2?(3*n+1)/2:id==="grow"?3*n/2:n/2;
      }
    }
    $("#bb-markers").innerHTML=jumps(dates);
    playback.start(tagOrbit(f),k,f.end,48,initialTick);
    initialTick=null;
    $("#bb-clock").hidden=alt;
    ticks.pause();
    if(!alt){
      r=receiver(word);
      explain($,f,r,which);
      ticks.start(t??(which==="x0"?1291:which==="x"?402:which==="fivex"?105:38),r.sim.end);
    }
  }
  function select(id){
    const k=id==="latch"?201:id.startsWith("loop")?364:id==="x0"?1:id==="w"?44:id==="p"?41:id.startsWith("xor")?seenAt[id][0][0]:0;
    start(id,id==="custom"?bits.value.match(/^[01]{0,512}$/)?.[0]??"":null,k);
    if(id==="custom"){bits.focus();bits.select();}
  }
  $(".bb").onclick=e=>{
    const b=e.target.closest("button")?.dataset;
    if(b?.example)select(b.example);
    if(b?.latch)start("latch",record(b.latch),201);
    if(b?.trial)start("track",record(b.trial),b.trial==="00000"?170:52,null,defaults,"00100");
    if(b?.loopPair)start("loop"+b.loopPair,null,cmd.value,ticks.value);
    if(b?.bk!=null)cmd.jump(+b.bk);
    if(b?.bt!=null)ticks.jump(+b.bt);
  };
  choice.onchange=()=>{
    if(direct(alt,choice.value))location.hash=fixedLink(ui,choice.value);
    else select(choice.value.replace(/^reader-/,""));
  };
  $("#listen-mode").onchange=()=>showLatch($,f,cmd.value);
  bits.form.onsubmit=editor.onsubmit=e=>{
    e.preventDefault();
    if(!bits.form.reportValidity()||(!editor.hidden&&!editor.reportValidity()))return;
    if(which==="latch")return start("latch",record(bits.value),201);
    if(which==="track")return start(which,record(bits.value),0,null,defaults,payload.value);
    const word=!alt?bits.value:editor.hidden?unary.repeat(+bits.value):encode(bits.value.toUpperCase());
    start(alt?which:"custom",word,0,null,slots.map(x=>x.value.toUpperCase()));
  };
  $("#share").onclick=()=>{
    cmd.pause();ticks.pause();playback.pause();
    share(navTo("simulator",{computer,run:which,k:cmd.value,...playback.position(),...(direct(alt,which)?{view:"reader"}:{}),...(which==="custom"||alt?{bits:f.word}:{}),
      ...(which==="latch"?{listen:$("#listen-mode").value}:which==="track"?{payload:f.payload}:
        alt?(editor.hidden?{}:{table:f.rules.slice(0,4).map(letters).join(",")}):{t:ticks.value})}));
  };
  const raw=params.get("bits")??"",id=params.get("run");
  const initial=example(id)&&!!example(id)[5]===alt?id:alt?"a2":id==="custom"?"custom":"x0";
  const custom=initial==="custom";
  const valid=custom?/^[01]{0,512}$/:initial==="latch"?/^(10000000|01000000){5}$/:initial==="track"?/^(10000000|01000000){0,64}$/:
    ["grow","collatz"].includes(initial)?/^(10000000){1,64}$/:/^(1000|0100|0010|0001){0,128}$/;
  const tape=(alt&&params.has("bits")||custom)&&valid.test(raw)?raw:custom?"":null;
  const table=(params.get("table")??"").split(",");
  $("#listen-mode").value=params.get("listen")==="launch"?"launch":"read";
  start(initial,tape,params.get("k")??(initial==="latch"?201:initial==="x0"?1:0),params.get("t"),
    table.length===4&&table.every(w=>/^[ABCD]{0,8}$/.test(w))?table:defaults,
    /^[01]{1,16}$/.test(params.get("payload"))?params.get("payload"):"1011");
  return {dispose(){playback.dispose();cmd.pause();ticks.pause();reader.pause();}};
}
