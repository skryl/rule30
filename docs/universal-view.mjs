import {programs,execute,instruction,limit,pass,step} from "./universal-engine.mjs";
import {readerPanel,readerView} from "./reader-view.mjs";
import {programPanel,linkProgram,liveStrip,showQueue} from "./program-view.mjs";
import {counterOrbit} from "./program-orbit.mjs";
import {transport,controls,lane} from "./bobbin-view.mjs";

const fmt=n=>n.toLocaleString("en-US");
const opName=op=>op.join(" ").toUpperCase();
const home="https://github.com/skryl/rule30/blob/main/";
function layout(){
  const presets=Object.entries(programs).map(([k,[name]])=>`<option value="${k}">${name}</option>`).join("");
  return `<div class="bb um">
  <section class="card">
    <div class="run-editor">
      <form id="cm-editor">
        <label class="run-picker"><span>Counter program</span><select id="cm-example" aria-label="Counter program">${presets}<option value="custom">Custom program</option></select></label>
        <div class="um-inputs">
          <label>A <input id="cm-a" inputmode="numeric" maxlength="64" required pattern="[0-9]+"></label>
          <label>B <input id="cm-b" inputmode="numeric" maxlength="64" required pattern="[0-9]+"></label>
        </div>
        <label class="run-input"><span>Instructions · start at line 0</span><textarea id="cm-code" rows="3" maxlength="4096" autocomplete="off" autocapitalize="characters" spellcheck="false" required></textarea></label>
        <button class="solid">Load program</button>
        <div id="cm-error" role="alert"></div>
      </form>
    </div>
    <p class="run-method"><strong>External control.</strong> Rule 30 supplies the moving tile values. The reader selects addresses, routes carries, takes jumps and recognizes STOP.</p>
    ${programPanel(`<div class="run-code">
        <div class="bb-head"><h3>Instructions</h3><b id="cm-status"></b></div>
        <div id="cm-list" aria-label="Loaded instructions"></div>
      </div>`)}
      <div class="run-counters">
        <div id="cm-values"></div>
        <div id="cm-action"></div>
        ${liveStrip}
        ${transport("cm","Step")}
        <div id="cm-jump" class="bb-options bb-seek"></div>
      </div>
    <details class="run-inspect"><summary>Inspect the Rule 30 reads for this step</summary>${readerPanel("counter")}</details>
    <div class="um-isa">
      <p><code>INC A 1</code> Add one to A, then jump to line 1.</p>
      <p><code>DEC B 2 3</code> If B is zero, jump to 2. Otherwise subtract one and jump to 3.</p>
      <p><code>STOP</code> Halt. A jump to a missing line also halts.</p>
    </div>
    <p>Use either counter with INC or DEC. The model has no register limit. This browser replays up to ${fmt(limit)} steps of a 128-line program.</p>
  </section>
  <section class="card">
    <div class="bb-head"><h2>Inside this step · prime encoding</h2><span class="light" id="cm-period"></span></div>
    <p>Two verified compilers can translate the same counter program. Here a prime encoding makes small examples practical to replay bit by bit. The <a class="source" href="#simulator?computer=eight&run=track&k=141">eight-rule compiler</a> puts the whole program inside one much longer instruction.</p>
    <p id="cm-recipe"></p>
    <p id="cm-limited" hidden>The binary tape exceeds the preview budget. You can still run the counter program or try smaller starting values.</p>
    <div id="cm-tag">
      <div class="bb-grid">
        <div>
          <div class="bb-title"><span id="pop-label"></span><span id="pop-size"></span></div>
          <div class="bb-stream" id="pop-data"></div>
          <div id="pop-action"></div>
          ${transport("pop","Pop")}
          <div class="bb-options bb-seek" id="pop-jump"></div>
        </div>
        <div>
          <div class="bb-head"><h3>Cyclic tag instructions</h3><b id="pop-phase"></b></div>
          <div id="pop-rules"></div>
          <p>Pop the first bit. On a 1, append the indicated word. On a 0, append nothing. Advance one phase either way.</p>
        </div>
      </div>
    </div>
    <details id="cm-full"><summary>Exact binary program and live tape</summary>
      <p>The left column numbers each phase. An ε means the empty word.</p>
      <pre id="cm-rules" tabindex="0"></pre>

      <pre id="cm-tape" tabindex="0"></pre>
    </details>
    <details><summary>How two sweeps implement one instruction</summary>
      <p>Write the counter values as a single number N = 2ᴬ × 3ᴮ. Each copy of the data record counts one unit. A register is zero exactly when N is indivisible by that register’s prime. The cyclic phase keeps track of N modulo six, enough to test both primes.</p>
      <p>The first sweep converts records to work blocks. An increment makes two or three blocks per record. A decrement makes one per complete group of two or three. The last two bits select a jump. The second sweep turns blocks back into records, restores the original count on the zero branch and lines up the next instruction. STOP leaves one final high in the last phase, then empties the tape.</p>
      <div class="bb-links"><a class="source" href="${home}research/compass/abacus/README.md">Compiler and source theorem →</a><a class="source" href="${home}Rule30/CompassAbacusOrbit.lean">Lean proof of halt equivalence →</a></div>
    </details>
  </section>
  <section class="card">
    <h2>Two ways to observe a program</h2>
    <p>The moving reader above supplies addresses, carry routing and control flow. The two-sweep translation here is a separate check at the source level. One step may take thousands of tag operations. The browser checks the binary result against the counter instruction whenever the preview fits.</p>
    <p>A compiler can encode any two-counter program for a fixed eight-rule cyclic tag system. In the associated Rule 30 test an external reader constructs and checks a possible history from the width of the row. This leaves open how to run the computation in Rule 30 itself.</p>
    <div class="bb-links"><a class="source" href="#simulator?computer=eight&amp;study=current-row">Try the current-row reader →</a></div>
    <div class="bb-links"><a class="source" href="#simulator?computer=bobbin">Try a physical receiver →</a>
      <a class="source" href="#proof?route=tags">Universality checklist →</a></div>
  </section></div>`;
}


function brief(word){
  return word.length>15?word.slice(0,7)+"…"+word.slice(-5)+" · "+word.length:word||"ε";
}
function jumpButtons(e,controls,events){
  e.replaceChildren();
  for(const [i,title] of events){
    const b=document.createElement("button");
    b.textContent=title;
    b.onclick=()=>controls.jump(i);
    e.append(b);
  }
}
export function universalView({main,params,share,navTo,shareButton,intro,computer}){
  main.innerHTML=intro("","",'<a class="plain" href="#proof?route=tags">Universality</a>'+shareButton)+layout();
  const $=id=>main.querySelector(id),sel=$("#cm-example"),code=$("#cm-code"),a=$("#cm-a"),b=$("#cm-b");
  const reader=readerView(main,"counter",i=>cm.jump(i));
  const cm=controls($,"cm",show,()=>pops.pause());
  const pops=controls($,"pop",showPop,()=>cm.pause());
  const playback=linkProgram(main,cm,()=>{pops.pause();reader.pause();});
  let run,trial,loaded,preselect=0,initialTick=params.get("tick");
  function showPop(k){
    const state=trial.at(k),{phase,data,mark,append}=state;
    const {P,rules}=run.table;
    const label=k===trial.end?trial.stop?"Empty tape":"Next instruction":mark?"Last high":k<trial.split?"First sweep":"Second sweep";
    $("#pop-label").textContent=label+" · "+fmt(k)+" / "+fmt(trial.end);
    $("#pop-size").textContent=fmt(data.length)+(data.length===1?" bit":" bits");
    $("#pop-data").innerHTML=lane(data,phase,P,trial.phase+trial.split,Infinity,true);
    $("#pop-phase").textContent="Phase "+phase;
    $("#pop-rules").innerHTML=Array.from({length:5},(_,j)=>{
      const i=(phase+P+j-2)%P;
      return `<div class="um-line ${phase===i?"here":""}"><span>${i}</span><code>${brief(rules[i])}</code></div>`;
    }).join("");

    $("#pop-action").textContent=!data?"Tag program halted. The queue is empty.":
      k===trial.end?"Both sweeps agree with the next counter state. Advance one step above to continue.":
      mark?"The final 1 has reached the marked phase. One more pop empties the tape.":
      "Read "+data[0]+" at phase "+phase+". "+(append?"Append "+fmt(append.length)+" bits.":"Append nothing.")+" Move to phase "+(phase+1)%P+".";
    if($("#cm-full").open)$("#cm-tape").textContent="Phase "+phase+" · "+(data||"ε");
  }
  function show(i){
    playback.sync(i);
    const s=run.history[i],next=step(run.code,s),op=instruction(run.code,s.pc);
    const [name,key]=op;
    const list=$("#cm-list"),end=run.history.length-1;
    $("#cm-status").textContent=!next?"Halted":i===end?"Replay limit":"Step "+fmt(i)+" · line "+s.pc;
    list.querySelector(".here")?.classList.remove("here");
    const line=list.children[Math.min(s.pc,run.code.length)];
    line.classList.add("here");
    if(line.offsetTop<list.scrollTop||line.offsetTop+line.offsetHeight>list.scrollTop+list.clientHeight)
      list.scrollTop=line.offsetTop-list.clientHeight/2;
    $("#cm-values").innerHTML=["a","b"].map(v=>`<div><h3>Register ${v.toUpperCase()}</h3><strong>${s[v]}</strong>
      ${next&&next[v]!==s[v]?`<span>→ ${next[v]}</span>`:""}</div>`).join("");
    $("#cm-action").textContent=!next?(run.code[s.pc]?"STOP.":"Line "+s.pc+" is missing.")+" The source has halted.":
      (name==="inc"?"Add one to "+key.toUpperCase():s[key]?"Positive. Subtract one from "+key.toUpperCase():"Zero. Leave "+key.toUpperCase()+" unchanged")+
      " and jump to line "+next.pc+".";

    reader.show(run.reader.observe(i),i,end,"Line "+s.pc+" · "+opName(op)+
      (next?" · "+key.toUpperCase()+" goes from "+s[key]+" to "+next[key]+". Next line "+next.pc+".":" · Reader stopped."));
    pops.pause();
    trial=pass(run.table,s);
    $("#cm-tag").hidden=!!trial.limited;
    $(".run-live").hidden=!!trial.limited;
    if(!trial.limited){
      $("#run-queue-title").textContent="Encoded queue · step "+fmt(i);
      showQueue(main,trial.at(0),"The cyclic tag encoding of both counters at this step. Explore the individual pops below.");
    }
    $("#cm-limited").hidden=!trial.limited;
    const n="2^"+s.a+" × 3^"+s.b+(Number.isFinite(trial.n)?" = "+fmt(trial.n):"");
    $("#cm-recipe").textContent="Line "+s.pc+" starts at phase "+trial.phase+". Encode A and B as "+n+
      " copies of a "+run.table.D.length+"-bit record, then 10.";
    if(trial.limited)$("#cm-tape").textContent="Tape preview unavailable";
    else{
      jumpButtons($("#pop-jump"),pops,[[0,"Snapshot"],[trial.split,"Second sweep"],
        ...trial.stop?[[trial.end-1,"Last high"]]:[],[trial.end,trial.stop?"Empty":"Result"]]);
      pops.start(preselect,trial.end);
    }
    preselect=0;
  }
  function full(){
    if(!$("#cm-full").open)return;
    if(!$("#cm-rules").textContent)$("#cm-rules").textContent=run.table.rules.map((rule,i)=>
      String(i).padStart(4)+"  "+(rule||"ε")).join("\n");
    if(!trial.limited)showPop(pops.value);
  }
  $("#cm-full").ontoggle=full;
  function load(i=0,j=0){
    let r;
    try{r=execute(code.value,a.value,b.value);}
    catch(e){$("#cm-error").textContent=e.message;return false;}
    run=r;
    loaded={example:sel.value,a:a.value,b:b.value,...(sel.value==="custom"?{program:code.value}:{})};
    $("#cm-error").textContent="";
    $("#cm-rules").textContent="";
    $("#cm-period").textContent=run.table.P+" phases";
    const list=$("#cm-list"),visits=new Map();
    list.replaceChildren();
    run.history.forEach(({pc},step)=>{
      if(!visits.has(pc))visits.set(pc,[]);
      visits.get(pc).push(step);
    });

    const last=run.history.at(-1),end=run.history.length-1;
    function line(op,pc){
      const slots=visits.get(pc),row=document.createElement("button");
      row.className="um-line";
      row.innerHTML=`<span>${pc}</span><code>${opName(op)}</code>`;
      row.disabled=!slots;
      row.title=slots?"Jump to next visit · "+slots.length+" in replay":"Never visited in replay";
      row.onclick=()=>cm.jump(slots.find(n=>n>cm.value)??slots[0]);
      list.append(row);
    }
    run.code.forEach(line);
    if(last.pc>=run.code.length)line(["stop","·","missing"],last.pc);
    jumpButtons($("#cm-jump"),cm,[[0,"Start"],[end,step(run.code,last)?"Replay limit":"Halt at "+fmt(end)]]);
    preselect=j;
    playback.start(counterOrbit(run),i,end,408,initialTick);
    initialTick=null;
    full();
    return true;
  }
  function choose(name,initial=false){
    if(name!=="custom"&&!Object.hasOwn(programs,name))name=initial?"transfer":"custom";
    sel.value=name;
    if(name==="custom"&&!initial){cm.pause();pops.pause();playback.pause();code.focus();return;}
    const [,x,y,src]=programs[name]??programs.transfer;
    a.value=initial?params.get("a")??x:x;
    b.value=initial?params.get("b")??y:y;
    code.value=name==="custom"?params.get("program")?.slice(0,4096)??src:src;
    if(!load(initial?params.get("step"):0,initial?params.get("pop"):0)&&initial){
      const message=$("#cm-error").textContent;
      choose("transfer");
      $("#cm-error").textContent="Opened the transfer example. "+message;
    }
  }
  $("#cm-editor").onsubmit=e=>{e.preventDefault();load();};
  sel.onchange=()=>choose(sel.value);
  code.oninput=()=>{sel.value="custom";};

  $("#share").onclick=()=>{
    cm.pause();pops.pause();playback.pause();
    share(navTo("simulator",{computer,...loaded,step:cm.value,pop:trial.limited?0:pops.value,...playback.position()}));
  };
  choose(params.get("example"),true);
  return {dispose(){cm.pause();pops.pause();playback.dispose();reader.pause();}};
}
