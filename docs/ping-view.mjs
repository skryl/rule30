import {templates, simulation, period, ages, targets, maxBits} from "./ping-engine.mjs";
import {$,$$,icon,controls} from "./player.mjs";
import {proof} from "./research.mjs";

const revision="c4ed4de4486e317a7b2f92accc7e52d83677cb16";
const link=(file,name,line)=>proof("CompassBellCrestTempoFieldCarryPing"+file,"Ping."+name,revision,line);
const num=n=>n.toLocaleString("en-US");
const example=(word,title)=>`<a class="ping-example" href="#circuits?demo=ping&word=${word}">${title} <b>${word}</b></a>`;

function track(i){
  const age=ages[i];
  return `<div class="ping-track" data-reading="${i}">
    <span class="ping-when">${age?"t − "+num(age):"Now"}<small></small></span>
    <span class="ping-ribbon" aria-hidden="true">${'<i></i>'.repeat(21)}</span>
    <span class="ping-match"><b>·</b><span> / ${targets[i]}</span></span>
  </div>`;
}

function setup(word){
  return `<div class="bar ping-config">
    <form id="ping-input">
      <label for="ping-word">Data bits</label>
      <input id="ping-word" value="${word}" maxlength="${maxBits}" pattern="[01]{1,12}" required
        inputmode="numeric" autocomplete="off" title="Enter 1 to 12 binary digits">
      <button class="outline">Load</button>
    </form>
    <div class="row">${example("0","Quiet")}${example("1","Double")}${example("111","Repeat")}</div>
  </div>`;
}

function station(){
  return `<div class="ping-tracks">
    <div class="ping-title"><h2>Site −8,720</h2>
      <div class="ping-choice" role="group" aria-label="Detector">
        <button data-size="4">Four readings</button>
        <button data-size="6">Six readings</button>
      </div>
    </div>
    <div class="ping-header"><span>Read at</span><span>Time moves right →</span><span>Bit / Need</span></div>
    <div class="ping-set" id="ping-a"><p>Previous transition</p>${track(2)}${track(3)}</div>
    <div class="ping-set" id="ping-b"><p>Or one turn earlier</p>${track(0)}${track(1)}</div>
    <div class="ping-set" id="ping-c"><p>And both of these</p>${track(4)}${track(5)}</div>
    <p class="ping-key">Each strip shows adjacent ticks of one cell. Teal means 1. Only the outlined bits count.</p>
  </div>`;
}

function summary(r){
  return `<aside class="ping-summary">
    <div class="ping-label">External test</div>
    <h2 id="ping-status"></h2>
    <p id="ping-why"></p>
    <div class="ping-label">Cyclic tag program</div>
    <p id="ping-pair"></p>
    <div class="ping-label">Marked commands · ${r.marks.length}</div>
    <div class="ping-list">${r.visits.filter(p=>p.marked).map(p=>
      `<button class="jump" data-at="${p.tick}"><span>Step ${num(p.step)}</span><b>t ${num(p.tick)}</b>${icon("right",15)}</button>`).join("")||
      '<p>The oscillator keeps its rhythm forever on this input.</p>'}</div>
  </aside>`;
}

function guide(r){
  return `<section class="card ping-guide">
    <h2>Try a pair of consecutive marks</h2>
    <p>Load <a href="#circuits?demo=ping&word=1&t=755333">1 at tick 755,333</a>. The four readings are
      <code>1100</code>. Step forward one tick to see the match disappear. Choose the next marked command,
      then switch to six readings to catch that second mark.</p>
    <p>A mark means the 32-slot cyclic tag program read a 1 at slot 25. It keeps writing afterward.
      These runs demonstrate detection for one program and encoding. General halting remains open.</p>
    <details><summary>What is running inside Rule 30?</summary>
      <p>Encode each digit as 10 followed by the digit and prepend 100. Your code is <code>${r.code}</code>.
        The program first generates pairs from this code. The repeating suffix 100 then supplies more pairs.
        This replay includes two suffix cycles. The original source is stepped separately to label the reports.</p>
      <p>In each 149,221-tick turn, one bit returns from the last pair and meets the fresh operand.
        At site −8,720, offset 8,435 shows the inverted operand and offset 9,228 shows the inverted result.
        Two changes spaced 793 ticks apart can only occur at those offsets. The detector scans every tick
        without knowing the current turn.</p>
      <p>The first two highs identify a transition. The two lows confirm a high operand and a high result.
        A second pair of possible highs covers consecutive marks. The history spans 298,443 ticks for four
        readings and 447,664 ticks for six. The comparison is external.</p>
      <div class="row">${link("","synced",70)}${link("Read","receive",70)}${link("Fixed","encoded",83)}</div>
    </details>
    <details><summary>How does this replay cover millions of ticks?</summary>
      <p>The packed Rule 30 runner recorded one full turn of this column for each of the four possible
        input pairs. Lean proves that other cells outside the pair’s installation cannot change those
        traces. The browser joins the recordings, reading the returning bit from the column to choose the
        next turn. It then runs the detector on the entire bit string. No match times are stored.</p>
      <p>With a common pair of periodic backgrounds, the proof preserves every mark through a chosen
        margin and guarantees whether any mark ever occurs. The first report comes 613 ticks after
        the physical second contact.</p>
      <div class="row">${link("Slice","fixedReplay",56)}
        <a class="source" href="https://github.com/skryl/rule30/blob/main/research/tempo/field_carry_ping/README.md">Replay and proof →</a>
      </div>
    </details>
  </section>`;
}

function display(r){
  const tracks=ages.map((_,i)=>{
    const el=$('[data-reading="'+i+'"]');
    return {el, cells:$$("i",el), time:$("small",el), value:$("b",el)};
  });
  function frame(t,size){
    const matches=tracks.map(({el,time,cells,value},i)=>{
      const at=t-ages[i], bit=r.bits[at];
      time.textContent=at>=0?"tick "+num(at):"unavailable";
      value.textContent=bit??"·";
      el.dataset.match=at<0?"pending":bit===targets[i]?"yes":"no";
      cells.forEach((cell,j)=>{
        const c=r.bits[at+j-10];
        if(cell.dataset.bit!==String(c))cell.dataset.bit=c??"-";
      });
      return bit===targets[i];
    });
    for(const [id,i] of [["a",2],["b",0],["c",4]])
      $("#ping-"+id).classList.toggle("matched",matches[i]&&matches[i+1]);
    const onset=r.onsets.includes(t), mark=r.reports.includes(t);
    const fired=onset||size===6&&mark;
    const next=r.reports.find(time=>time>t);
    $("#ping-status").textContent=onset?"Run begins":fired?"Consecutive mark":mark?"Second mark missed":
      t<2*period?"Filling history":"No match";
    $("#ping-status").classList.toggle("hit",fired);
    $("#ping-why").textContent=onset?"Both older bits are high and both recent bits are low.":
      fired?"The extra readings find the transition one turn earlier. The two recent bits are low.":
      mark?"Four readings catch the first mark in a run. Switch to six to catch both.":
      t<2*period?"The first comparison needs 298,442 previous ticks.":
      next?"The next mark will be visible at tick "+num(next)+".":"No more marked commands in this replay.";
    const p=r.visits[Math.floor(t/period)];
    $("#ping-pair").textContent=`Turn ${p.k+1} · ${p.generated?"Generated suffix":"Encoded input"}. `+
      `The pair reads ${p.a} then ${p.b}. Step ${num(p.step)} visits slot ${p.slot} with ${num(p.size)} symbols in the queue.`+
      (p.marked?" Physical contact at tick "+num(p.contact)+".":"");
    for(const b of $$("[data-at]"))b.classList.toggle("active",+b.dataset.at===t);
  }
  return frame;
}

export function pingView({main,params,share,navTo,shareButton,intro,go,spec}){
  const input=params.get("word");
  const word=input&&/^[01]{1,12}$/.test(input)?input:"1";
  const r=simulation(templates(spec),word);
  let size=params.get("size")==="6"?6:4, tick=0, playing=false, handle=0, clock=0;
  const controller=new AbortController();
  main.innerHTML=intro("Four readings, one column",
    "Watch a returning bit meet new data. Detect the marked commands using site −8,720 alone.",shareButton)+
    `<section class="bench ping" aria-label="Stationary column replay">
      ${setup(word)}<div class="ping-main">${station()}${summary(r)}</div>
      ${controls("mark")}</section>${guide(r)}`;
  const draw=display(r), scrub=$("#scrub"), play=$(".play"), speed=$("#speed");
  $("#end").textContent=num(r.end);
  scrub.max=r.end;
  $(".markers").innerHTML=r.reports.map(t=>`<i style="left:${100*t/r.end}%"></i>`).join("");
  const points=r.reports.length?r.reports:r.visits.map(p=>p.tick);
  function button(){
    play.setAttribute("aria-label",playing?"Pause":"Play");
    play.title=(playing?"Pause":"Play")+" (space)";
    play.innerHTML=icon(playing?"pause":"play",20);
  }
  function pause(){
    if(!playing)return;
    playing=false;cancelAnimationFrame(handle);button();
  }
  function seek(t,stop=true){
    if(stop)pause();
    tick=Math.max(0,Math.min(r.end,Math.round(t)));
    if(tick===r.end)pause();
    scrub.value=tick;
    scrub.style.setProperty("--pct",tick*100/r.end+"%");
    $("#tick").textContent=num(tick);
    for(const a of ["back","prev","step","next"])
      $('[data-action="'+a+'"]').disabled=["back","prev"].includes(a)?tick===0:tick===r.end;
    draw(tick,size);
  }
  function advance(now){
    if(!playing)return;
    const elapsed=now-clock, rate=+speed.value;
    const upcoming=points.find(n=>n>tick);
    const near=points.some(n=>Math.abs(n-tick)<=7);
    const dt=Math.floor(elapsed*rate*(near?0.009:200));
    if(dt>0){
      const dest=upcoming&&upcoming-tick>7?upcoming-7:upcoming??r.end;
      seek(Math.min(dest,tick+dt),false);
      clock=now+(points.includes(tick)?1250/rate:0);
    }
    if(playing)handle=requestAnimationFrame(advance);
  }
  function start(){
    if(playing)return pause();
    if(tick===r.end)seek(0);
    playing=true;button();clock=performance.now();
    handle=requestAnimationFrame(advance);
  }
  const actions={play:start, restart:()=>seek(0), back:()=>seek(tick-1), step:()=>seek(tick+1),
    prev:()=>seek(points.findLast(t=>t<tick)??0), next:()=>seek(points.find(t=>t>tick)??r.end)};
  for(const el of $$(".ping [data-action]"))el.onclick=actions[el.dataset.action];
  for(const el of $$("[data-at]"))el.onclick=()=>seek(+el.dataset.at);
  function choose(n){
    size=n;
    $("#ping-b").hidden=size===4;
    for(const el of $$("[data-size]"))el.setAttribute("aria-pressed",+el.dataset.size===size);
    draw(tick,size);
  }
  for(const el of $$("[data-size]"))el.onclick=()=>choose(+el.dataset.size);
  scrub.oninput=()=>seek(+scrub.value);
  $("#ping-input").onsubmit=e=>{
    e.preventDefault();go(navTo("circuits",{demo:"ping",word:$("#ping-word").value,size}));
  };
  $("#share").onclick=()=>share(navTo("circuits",{demo:"ping",word,size,t:tick}));
  window.addEventListener("keydown",e=>{
    if(e.altKey||e.metaKey||e.ctrlKey||$("dialog[open]")||e.target.closest("button,input,textarea,select,a,summary"))return;
    const name={" ":"play",ArrowRight:e.shiftKey?"next":"step",ArrowLeft:e.shiftKey?"prev":"back"}[e.key];
    if(name){e.preventDefault();actions[name]();}
  },{signal:controller.signal});
  choose(size);
  const initial=params.has("t")?Number(params.get("t")):r.reports[0]??755333;
  seek(Number.isFinite(initial)?initial:0);
  return {dispose(){pause();controller.abort()}};
}
