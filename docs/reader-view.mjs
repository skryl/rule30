import {traceWindow,mid,cols} from "./moving-reader.mjs";
import {icon} from "./player.mjs";

const fmt=v=>v.toLocaleString("en-US");
export function readerPanel(kind){
  const tag=kind==="tag";
  return `<section class="reader" aria-labelledby="r-title">
    <div class="bb-head"><h2 id="r-title">Rule 30 in this ${tag?"command":"instruction"}</h2>
      <span class="r-badge">External reader</span></div>
    <div class="r-body">
      <div class="r-chart">
        <div class="r-axis"><span id="r-left"></span><span id="r-site"></span><span id="r-right"></span></div>
        <canvas width="980" height="360" id="r-grid" role="img" aria-label="Rule 30 cells with time running down"></canvas>
        <div class="r-axis"><span id="r-origin"></span><span id="r-tick"></span><span id="r-end"></span></div>
        <div class="r-play">
          <button type="button" id="r-back" aria-label="Previous local tick">${icon("back",16)}</button>
          <button type="button" id="r-play" aria-label="Play the local Rule 30 window"></button>
          <button type="button" id="r-forward" aria-label="Next local tick">${icon("step",16)}</button>
          <input type="range" min="0" max="17" id="r-scrub" aria-label="Local Rule 30 tick">
          <button type="button" id="r-sample">Read tick</button>
        </div>
      </div>
      <div class="r-details">
        <div class="r-step"><button type="button" id="r-prev" aria-label="Previous source step">${icon("back",16)}</button>
          <b id="r-command"></b><button type="button" id="r-next" aria-label="Next source step">${icon("step",16)}</button></div>
        <label for="r-tap">Read a cell</label><select id="r-tap"></select>
        <div class="r-value"><output id="r-bit"></output><span id="r-coords"></span></div>
        <p id="r-context"></p>
      </div>
    </div>
    <p class="r-caption">${tag?
      "The Rule 30 patterns repeat every 17 ticks in a moving frame. The external reader chooses which bits to read, stores the queue of addresses, advances the phase and detects an empty queue.":
      "Rule 30 supplies instruction bits, register bits and carries. The reader tracks addresses, routes carries and follows jumps. It recognizes STOP."}</p>
    <details><summary>What happens on the row?</summary>
      <p>Each input and program bit starts in a 26-cell pattern. After 17 ticks every pattern has moved 17 sites right. These patterns repeat on one unedited row with the same periodic background at both ends. The green outline marks the sampled cell. Step through its neighborhood or choose another read.</p>
      <p>${tag?
        "At local tick 6 the reader samples the head. A 1 adds addresses from the current rule to the queue. A 0 suppresses that write. At tick 12 the selected cells show the output bits. The reader later samples the same tiles again. Only its list of addresses grows. The cells in the program tiles keep cycling.":
        "Each register bit has a direct and a complementary reading. The carry or borrow selects which address holds the next bit. Each instruction stores three control bits and two 17-bit targets. Both targets are read with the opcode. The reader gets the next carry from the same moving tile. A final borrow means the counter was zero, so the old addresses stay in use. The browser reserves enough bit positions for the preview."}</p>
      <p>All cells follow <code>left XOR (center OR right)</code>. The browser checks the tile boundaries and the 17-tick cycle, then computes the visible window tick by tick. An independent interpreter checks the steps. This assisted simulation still needs external memory and control.</p>
      <div class="bb-links"><a class="source" href="https://github.com/skryl/rule30/blob/main/Rule30/HiddenTile.lean">Tile identity in Lean →</a>
        <a class="source" href="#proof?lab=alarm">Why a fixed detector matters →</a></div>
    </details>
  </section>`;
}

export function readerView(root,kind,go){
  const $=id=>root.querySelector("#r-"+id);
  const canvas=$("grid"),ctx=canvas.getContext("2d"),select=$("tap"),seek=$("scrub");
  const tag=kind==="tag";
  let record,chosen,trace,tick=0,timer=null,index=0;
  function pause(){
    if(timer!==null)clearInterval(timer);
    timer=null;
    $("play").innerHTML=icon("play",16);
    $("play").setAttribute("aria-label","Play the local Rule 30 window");
  }
  function paint(t){
    tick=Math.max(0,Math.min(17,t));seek.value=tick;
    seek.style.setProperty("--pct",100*tick/17+"%");
    $("tick").textContent="Tick "+fmt(trace.start+tick);
    $("back").disabled=tick===0;
    $("forward").disabled=tick===17;
    ctx.fillStyle="#0a1118";ctx.fillRect(0,0,canvas.width,canvas.height);
    trace.rows.forEach((row,r)=>{
      ctx.globalAlpha=r>tick?0.22:1;
      row.forEach((b,j)=>{
        ctx.fillStyle=b?(r===tick?"#65eddb":"#bed0dc"):(r===tick?"#224447":"#17232d");
        ctx.fillRect(j*20+1,r*20+1,18,18);
      });
    });
    ctx.globalAlpha=1;ctx.lineWidth=4;ctx.strokeStyle="#adf86b";
    ctx.strokeRect(mid*20-1,chosen.phase*20-1,22,22);
    if(tick===17)pause();
  }
  function pick(){
    pause();
    chosen=record.list[select.selectedIndex];
    trace=traceWindow(record.rom,chosen);
    $("left").textContent=fmt(trace.left);
    $("site").textContent="Site "+fmt(chosen.site);
    $("right").textContent=fmt(trace.left+cols-1);
    $("origin").textContent=fmt(trace.start);
    $("end").textContent=fmt(trace.start+17);
    $("bit").textContent=chosen.value;
    $("coords").textContent="Tick "+fmt(chosen.tick)+" · site "+fmt(chosen.site);
    canvas.setAttribute("aria-label",chosen.name+" is "+chosen.value+" at tick "+chosen.tick+", site "+chosen.site+". Time runs down from tick "+trace.start+".");
    paint(chosen.phase);
  }
  function show(data,k,last,text){
    record=data;index=k;
    $("command").textContent=(tag?"Command ":"Step ")+fmt(k);
    $("prev").disabled=k===0;$("next").disabled=k===last;
    $("context").textContent=text;
    select.replaceChildren(...data.list.map(p=>new Option(p.name+" · "+p.value)));
    select.selectedIndex=!tag&&data.list.length>4?4:0;
    pick();
  }
  select.onchange=pick;
  $("prev").onclick=()=>go(index-1);
  $("next").onclick=()=>go(index+1);
  $("back").onclick=()=>{pause();paint(tick-1);};
  $("forward").onclick=()=>{pause();paint(tick+1);};
  $("sample").onclick=()=>{pause();paint(chosen.phase);};
  seek.oninput=()=>{pause();paint(+seek.value);};
  $("play").onclick=()=>{
    if(timer!==null)return pause();
    paint(0);
    $("play").innerHTML=icon("pause",16);
    $("play").setAttribute("aria-label","Pause the local Rule 30 window");
    timer=setInterval(()=>paint(tick+1),125);
  };
  return {show,pause};
}
