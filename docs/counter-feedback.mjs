// 52 consecutive cells at sites −20 through 31, most significant bit first.
// Rebuild with python3 scripts/site/counter-feedback.py.
// BEGIN measured rows
const captured = {
  bar: ["1190a770fe000", "1190a772c4d3e", "1190a4c57ed7b", "1190a722317bd", "1190a772c4d3e", "1190a4c57ed7b", "1190a5820bf9a", "1190a772c4d3e", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b", "1190a722317bd", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b"],
  blank: ["1190a77000000", "1190a4c57ed7b", "1190a5820bf9a", "1190a772c4d3e", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b"],
  single: ["1190a4c200000", "1190a5820bf9a", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b", "1190a722317bd", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b"],
  pins: ["1190a77900000", "1190a772c4d3e", "1190a4c57ed7b", "1190a722317bd", "1190a772c4d3e", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b", "1190a5820bf9a"],
  single30: ["1190a77000002", "1190a4c57ed7b", "1190a5820bf9a", "1190a772c4d3e", "1190a4c57ed7b", "1190a5820bf9a", "1190a4c57ed7b", "1190a722317bd", "1190a4c57ed7b"]
};
// END measured rows

export const period = 69537;
export const presets = [
  {key:"count", source:"bar", title:"Count from 0 to 4", mode:"up", start:0},
  {key:"empty", source:"blank", title:"Blank east · 2 to 3", mode:"up", start:2},
  {key:"carry", source:"single", title:"Carry through 7 to 8", mode:"up", start:7},
  {key:"small", source:"pins", title:"Two input sites · 0 to 2", mode:"up", start:0},
  {key:"down", source:"pins", title:"Count down from 1", mode:"down", start:1},
  {key:"total", source:"single30", title:"Two counters · site 30 high", mode:"total", start:1},
  {key:"control", source:"blank", title:"Two counters · site 30 low", mode:"total", start:1},
  {key:"shared", source:"pins", title:"Two counters · transfer and halt", mode:"shared", start:1},
  {key:"both", source:"pins", title:"Two counters · zero branch", mode:"both", start:0}
];

const number = n => n.toLocaleString("en-US");
const strip = word => word.match(/../g).join(" ");
const fail = message => {throw new Error("Counter replay · "+message)};
const check = (ok,message) => {if(!ok) fail(message)};

// Only the first row of each window comes from the file. Both boundaries
// move inward by one cell on every step, so no guessed neighbors enter.
export function windowAt(hex) {
  if(!/^[0-9a-f]{13}$/.test(hex)) fail("invalid row");
  const rows = [parseInt(hex,16).toString(2).padStart(52,"0")];
  for(let t=1;t<=9;t++) {
    const prev=rows[t-1];
    let next="";
    for(let i=1;i<prev.length-1;i++) next += Number(prev[i-1]) ^ (Number(prev[i]) | Number(prev[i+1]));
    rows.push(next);
  }
  return (t,site)=>{
    const bit=rows[t]?.[site+20-t];
    if(bit===undefined) fail("outside captured cone");
    return Number(bit);
  };
}

function packet(hex,index) {
  const at=windowAt(hex);
  const q=at(0,5), raw=at(0,4), feedback=at(1,5), digit=at(2,5);
  check(feedback===1-q*raw && digit===(q^raw),"bad site-5 result");
  const flags=[at(1,2),at(2,3),at(4,3),at(6,0)];
  check(flags.join("")===[q*raw,1-q,(1-q)*(1-raw),1-raw].join(""),"bad flag contacts");
  return {at,tick:index*period,q,raw,feedback,digit,flags};
}

function bits(n,reverse=false) {
  return [...n.toString(2)].reverse().map((d,k,a)=>String(Number(d)^Number(reverse))+(k+1===a.length?"0":"1")).join("");
}

function decode(word,inverted) {
  const pairs=word.match(/../g);
  check(pairs.length*2===word.length && pairs.every((p,j)=>p[1]===(j+1===pairs.length?"0":"1")),
    "missing continuation flag");
  return pairs.reduce((n,p,j)=>n+2**j*(Number(p[0])^Number(inverted)),0);
}

function value(mode,a,b) {
  return mode==="both" || mode==="shared" || mode==="total" ? "A = "+a+"   B = "+b : String(a);
}

export function replay(key="count") {
  const example=presets.find(p=>p.key===key);
  if(!example) fail("unknown example");
  const {mode,source}=example;
  const packets=captured[source].map(packet);
  const initial=packets[0].at;
  const sites=Array.from({length:24},(_,i)=>8+i).filter(i=>initial(0,i));
  check(packets[0].q===1,"missing initial carry");
  for(let i=1;i<packets.length;i++) {
    check(packets[i-1].feedback===packets[i].q,"site 5 did not return");
  }
  let a=example.start, b=0, digitIndex=0, writing="", adding=mode!=="down";
  let queue=mode==="both"?bits(b)+bits(a,true):mode==="shared"?bits(b):bits(a,mode==="down");
  if(mode==="total") queue=bits(2**(a+b+1)-1-a);
  const frames=[], values=[value(mode,a,b)];
  for(let i=0;2*i+2<packets.length;i++) {
    const data=packets[2*i], flag=packets[2*i+1];
    const pair=String(data.raw)+flag.raw;
    const before=queue, head=queue.slice(0,2);
    const markers=flag.flags.map((pulse,k)=>pulse?(k===3?"0":"1"):"").join("");
    const out=String(data.digit)+markers;
    const hit=!!flag.flags[2], ok=pair===head;
    const boundary=ok && flag.raw===0;
    const previous=values.at(-1), increment=adding;
    let halt=false;
    if(ok) {
      queue=queue.slice(2)+out;
      writing+=out;
      if(boundary) {
        halt=!adding && hit;
        if(halt) check(a===0,"unexpected zero signal");
        else {
          const decoded=decode(writing,!adding);
          if(mode==="total") {
            const size=writing.length/2, next=hit?0:decode(writing,true);
            check(hit===(a===0) && next===Math.max(a-1,0) && size-1-next===b+1,"wrong transfer");
            halt=hit;
            a=next;
            b=size-1-next;
          } else if(mode==="shared") {
            check(decoded===b+1 && hit===(a===0),"wrong shared transfer");
            b=decoded;
            halt=hit;
            if(!halt) {
              a--;
              check(decode(writing,true)===a,"wrong complement");
            }
          } else if(mode==="both" && adding) {
            check(decoded===b+1,"wrong second counter");
            b=decoded;
          } else {
            check(decoded===a+(adding?1:-1),"wrong counter result");
            a=decoded;
          }
          if(mode!=="both") check(queue===writing,"wrong counter word");
          values.push(value(mode,a,b));
        }
        if(mode==="both") adding=!adding;
        writing="";
      }
    }
    const frame={data,flag,before,head,pair,out,ok,hit,boundary,halt,after:queue,previous,
      current:values.at(-1),digitIndex,increment,alarm:hit?flag.tick+4:null};
    frames.push(frame);
    if(!ok || halt) break;
    digitIndex=boundary?0:digitIndex+1;
  }
  const last=frames.at(-1);
  check(last && (!last.ok || last.halt),"capture ended before the result");
  return {example,sites,frames,values,nextRaw:packets[2*frames.length].raw,accepted:frames.filter(f=>f.ok).length,halt:last.halt};
}

const symbols={
  reset:"M3 5v6h6M3 11a9 9 0 1 1 2 7", back:"M15 5l-7 7 7 7",
  play:"M6 4v16l13-8Z", pause:"M6 5h3v14H6Zm9 0h3v14h-3Z", next:"M9 5l7 7-7 7"
};
function icon(name) {
  const fill=["play","pause"].includes(name)?"currentColor":"none";
  return `<svg aria-hidden="true" width="17" height="17" viewBox="0 0 24 24" fill="${fill}" stroke="currentColor"
    stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="${symbols[name]}"/></svg>`;
}
function control(name,label) {
  return `<button type="button" class="${name==="play"?"play":"icon"}" data-cf-action="${name}"
    aria-label="${label}" title="${label}">${icon(name)}</button>`;
}

export function markup() {
  return `<section class="card cf-demo" data-counter-feedback aria-label="Physical binary counter">
    <div class="cf-top">
      <div><h2>Binary arithmetic on one Rule 30 row</h2>
        <p>Step through measured pairs of cells. The queue checks what comes back.</p></div>
      <label>Recorded run<select data-cf-select>${presets.map(p=>`<option value="${p.key}">${p.title}</option>`).join("")}</select></label>
    </div>
    <div class="cf-work">
      <div class="cf-left">
        <div class="cf-title"><h3>Counter value</h3><span data-cf-progress></span></div>
        <div class="cf-value" data-cf-value></div>
        <div class="cf-ledger" data-cf-queue></div>
        <div class="cf-note" data-cf-note role="status"></div>
        <div class="cf-title cf-pin" data-cf-pin hidden>
          <span>Site 30 at tick 0</span>
          <div class="cf-tabs" role="group" aria-label="Compare initial rows">
            <button type="button" data-cf-case="control">Low</button>
            <button type="button" data-cf-case="total">High</button>
          </div>
        </div>
        <div class="cf-title"><h3>Pairs at site 4</h3><span data-cf-limit></span></div>
        <div class="cf-strip" data-cf-strip aria-label="Measured input pairs"></div>
        <div class="cf-player">
          ${control("reset","First pair")}${control("back","Previous pair")}${control("play","Play pairs")}${control("next","Next pair")}
          <input data-cf-range type="range" min="0" value="0" step="1" aria-label="Select measured pair">
          <button type="button" class="outline" data-cf-action="last"></button>
        </div>
      </div>
      <div class="cf-right">
        <div class="cf-title">
          <h3>Raw cells</h3>
          <div class="cf-tabs" role="group" aria-label="Choose a packet">
            <button type="button" data-cf-tab="data">Digit</button>
            <button type="button" data-cf-tab="flag">Continue bit</button>
          </div>
        </div>
        <div data-cf-plot></div>
        <div class="cf-title cf-scale"><span data-cf-tick></span><span>Time ↓</span></div>
        <div class="cf-probes" data-cf-probes></div>
        <p data-cf-feedback></p>
      </div>
    </div>
    <details class="cf-info">
      <summary>How to read the experiment</summary>
      <p data-cf-seed></p>
      <p>Each pair holds a binary digit followed by a continue bit. Digits arrive smallest place first.
      A final 0 in a pair ends the number. For example, <code>01 01 10</code> has digits 0, 0, 1 and represents 4.</p>
      <p>Site 5 holds the carry. One tick later it gives NAND of the carry and input.
      Two ticks after the start it gives their exclusive OR, the output digit.
      In the continue window, a high contact sends its labeled bit. A high overflow contact sends 1 and adds a digit. Low contacts send nothing.</p>
      <p>The browser evolves Rule 30 for nine ticks inside each captured window.
      Consecutive windows start 69,537 ticks apart on the same untouched orbit.
      The carry returns on every turn. Matching an arbitrarily long queue is still open.</p>
      <div class="bb-links">
        <a class="source" href="https://github.com/skryl/rule30/blob/main/research/penta_toll_swift/ripple/README.md">Arithmetic and proof →</a>
        <a class="source" href="https://github.com/skryl/rule30/blob/main/scripts/site/counter-feedback.py">Reproduce the readings →</a>
      </div>
    </details>
  </section>`;
}

function chips(word,highlight="",start=0,end=0) {
  return `<span class="cf-chips" aria-label="${strip(word)}">`+[...word].map((d,i)=>
    `<b aria-hidden="true" class="${i>=start && i<end?highlight:""}">${d}</b>`).join("")+"</span>";
}
function queueView(f) {
  return `<div><span>Queue before</span>${chips(f.before,"cf-head",0,2)}</div>
    <div><span>Read pair</span>${chips(f.pair,f.ok?"cf-head":"cf-error",0,2)}</div>
    <div><span>${f.ok?"Sent":"Sent · unused"}</span>${chips(f.out,"cf-sent",0,f.out.length)}</div>
    <div><span>${f.halt?"At halt":f.ok?"Queue after":"Unchanged"}</span>
      ${chips(f.after,f.ok?"cf-sent":"cf-error",f.ok?f.after.length-f.out.length:0,f.ok?f.after.length:2)}</div>`;
}
function message(f,mode) {
  if(!f.ok) return `First mismatch. Site 4 reads ${f.pair}, but the queue needs ${f.head}. The replay stops before this pair.`;
  if(mode==="total" && f.boundary) return f.halt ?
    `Site 3 signals zero at tick ${number(f.alarm)}. A stays zero and the new three-digit word gives B = 2. The program halts.` :
    "The completed word 11 10 has two digits. Complementing them gives A = 0. The width gives A + B = 1, so B = 1.";
  if(mode==="shared") return f.halt ?
    `B increments to 2. A was already zero, so site 3 signals halt at tick ${number(f.alarm)}.` :
    "The same digit encodes B directly and A by its complement. It changes from 0 to 1, transferring one from A to B.";
  if(f.halt) return `Site 3 goes high at tick ${number(f.alarm)}. ${mode==="both"?"A is zero, so the program halts.":"The complemented counter is zero."}`;
  if(!f.boundary) return `Digit ${f.digitIndex+1} writes ${f.data.digit}. The continue bit is high, so the next pair belongs to this number.`;
  if(mode==="both") return "Increment B. The next pair tests A for zero.";
  if(f.hit) return `The carry adds a new digit. The completed word ${strip(f.after)} represents ${f.current}.`;
  return `The continue bit is low. The completed word ${strip(f.after)} represents ${f.current}${mode==="down"?" with complemented digits":""}.`;
}
function seedText(run) {
  const {sites,example}=run;
  let east="Every site from 8 eastward starts low.";
  if(sites.length) east="Beyond site 7, only "+(sites.length===1?"site "+sites[0]+" starts high.":sites.length===2?"sites 8 and 11 start high.":"sites 12 through 18 start high.");
  const details={
    up:"The first digit starts with carry 1. Every complete number increments by one.",
    down:"Read the digits as their complements. The same row that counts from 0 to 2 now counts from 1 to zero.",
    total:"Read A by complementing the digits. The digit count is A + B + 1. The program starts at A = 1 and B = 0. It increments B and decrements A until the zero test succeeds. Compare site 30 high and low. Only the last continue bit differs between these two input streams.",
    shared:"One word holds B and its complement A. This run starts at A = 1 and B = 0. The program increments B, then decrements A if positive. It halts when that test sees zero. The inputs must sum to one less than a power of two.",
    both:"The program increments B and then decrements A if possible. A uses complemented digits. At zero it halts. This run shows the zero branch."
  };
  const end=example.key==="total"?
    ` After halt the next input is ${run.nextRaw}, but the queue begins with ${run.frames.at(-1).after[0]}. A further pass would fail.`:"";
  return `${east} ${details[example.mode]}${end}`;
}

const taps={
  data:[[0,4,"Input"],[0,5,"Carry"],[1,5,"NAND"],[2,5,"Sum"]],
  flag:[[1,2,"Send 1"],[2,3,"Send 1"],[4,3,"Overflow"],[6,0,"Send 0"]]
};
function plot(packet,tab,focus) {
  const label=tab==="data"?"Digit":"Continuation", [dt,site,name]=taps[tab][focus];
  let svg=`<svg class="cf-grid" viewBox="0 0 480 208" role="img"
    aria-label="${label} window. ${name} at site ${site}, tick ${number(packet.tick+dt)}, is ${packet.at(dt,site)}.">
    <text x="8" y="16">site</text>`;
  for(let x=-8;x<=16;x+=4) svg+=`<text text-anchor="middle" x="${70+16*x+128}" y="16">${x}</text>`;
  for(let t=0;t<=9;t++) {
    const y=26+t*17;
    if(t%3===0) svg+=`<text text-anchor="end" x="34" y="${y+12}">+${t}</text>`;
    for(let x=-9;x<=16;x++) {
      const px=63+16*(x+8),bit=packet.at(t,x);
      const role=taps[tab].findIndex(([u,i])=>u===t && x===i);
      const cls=role<0?(bit?"cf-high":"cf-low"):role===focus?"cf-focus":"cf-tap";
      svg+=`<rect class="${cls}" x="${px}" y="${y}" width="14" height="15" rx="2">
        <title>Site ${x} · tick ${number(packet.tick+t)} · ${bit}</title></rect>`;
      if(role>=0) svg+=`<text class="cf-bit" x="${px+7}" text-anchor="middle" y="${y+12}">${bit}</text>`;
    }
  }
  return svg+"</svg>";
}

export function mount(root) {
  const host=root.querySelector("[data-counter-feedback]");
  if(!host) return ()=>{};
  const get=name=>host.querySelector("[data-cf-"+name+"]");
  const select=get("select"), slider=get("range");
  const control=name=>host.querySelector(`[data-cf-action="${name}"]`);
  const player=control("play");
  let run,index=0,tab="data",focus=3,timer=null;
  function playing(on) {
    if(timer!==null) clearInterval(timer);
    timer=null;
    const label=on?"Pause pairs":"Play pairs";
    player.title=label;
    player.setAttribute("aria-label",label);
    player.innerHTML=icon(on?"pause":"play");
    if(on) {
      if(index===run.frames.length-1) show(0);
      timer=setInterval(()=>{
        show(index+1);
        if(index===run.frames.length-1) playing(false);
      },1400);
    }
  }
  function inspect() {
    const f=run.frames[index], p=f[tab];
    host.querySelectorAll("[data-cf-tab]").forEach(el=>el.setAttribute("aria-pressed",String(el.dataset.cfTab===tab)));
    get("plot").innerHTML=plot(p,tab,focus);
    const [dt,site]=taps[tab][focus];
    get("tick").textContent=`Site ${site} · tick ${number(p.tick+dt)} · level ${p.at(dt,site)}`;
    get("probes").innerHTML=taps[tab].map(([d,x,name],k)=>
      `<button type="button" aria-pressed="${k===focus}" data-cf-probe="${k}">
        <b>${p.at(d,x)}</b><span>${name}</span><small>Site ${x} · +${d}</small></button>`).join("");
    get("feedback").textContent=tab==="data" ?
      `Site 5 sends ${p.feedback} at tick ${number(p.tick+1)}. The same bit returns there 69,536 ticks later.` :
      `The continue bit is ${p.raw}. The high contacts send ${f.out.slice(1)} after the sum digit.`;
  }
  function show(i) {
    const frames=run.frames;
    index=Math.max(0,Math.min(frames.length-1,i));
    const f=frames[index];
    if(f.halt) {tab="flag";focus=2}
    slider.value=String(index);
    slider.style.setProperty("--pct",100*index/Math.max(1,frames.length-1)+"%");
    slider.setAttribute("aria-valuetext",`Pair ${index+1} of ${frames.length}`);
    control("reset").disabled=control("back").disabled=index===0;
    control("next").disabled=control("last").disabled=index===frames.length-1;
    get("progress").textContent=`Pair ${index+1} of ${frames.length}`;
    get("value").innerHTML=f.previous===f.current?
      `<b>${f.current}</b><span>${f.halt?"Halt":f.ok?"Reading digits":"Queue mismatch"}</span>`:
      `<span>${f.previous}</span><span aria-hidden="true">→</span><b>${f.current}</b>${f.halt?"<span>Halt</span>":""}`;
    get("queue").innerHTML=queueView(f);
    get("note").textContent=message(f,run.example.mode);
    get("note").classList.toggle("cf-bad",!f.ok);
    get("strip").querySelectorAll("button").forEach((el,k)=>el.setAttribute("aria-pressed",String(index===k)));
    inspect();
  }
  function load() {
    playing(false);
    run=replay(select.value);
    tab="data";
    focus=3;
    slider.max=String(run.frames.length-1);
    get("pin").hidden=run.example.mode!=="total";
    get("pin").querySelectorAll("button").forEach(el=>el.setAttribute("aria-pressed",String(el.dataset.cfCase===select.value)));
    get("seed").textContent=seedText(run);
    get("limit").textContent=run.accepted+" matched · "+(run.halt?"halt":"then mismatch");
    control("last").textContent=run.halt?"Show halt":"Show mismatch";
    get("strip").innerHTML=run.frames.map((f,i)=>`<button type="button" data-cf-jump="${i}"
      class="${f.ok?"":"cf-miss"}" aria-label="Pair ${i+1}, ${f.pair[0]} and ${f.pair[1]}, ${f.ok?"match":"mismatch"}">${f.pair}</button>`).join("");
    show(0);
  }
  function click(e) {
    const button=e.target.closest("button");
    if(!button || !host.contains(button)) return;
    const {cfAction,cfTab,cfProbe,cfJump,cfCase}=button.dataset;
    if(cfCase) {
      const saved=index, oldTab=tab, oldFocus=focus;
      select.value=cfCase;
      load();
      tab=oldTab;
      focus=oldFocus;
      show(saved);
      return;
    }
    if(cfAction==="play") return playing(timer===null);
    if(cfTab) {
      tab=cfTab;
      focus=tab==="data"?3:2;
      inspect();
    } else if(cfProbe!==undefined) {
      focus=Number(cfProbe);
      inspect();
      get("probes").children[focus].focus({preventScroll:true});
    } else if(cfJump!==undefined || cfAction) {
      playing(false);
      show(cfJump===undefined?({reset:0,back:index-1,next:index+1,last:run.frames.length-1})[cfAction]:Number(cfJump));
    }
  }
  function seek(){playing(false);show(Number(slider.value))}
  host.addEventListener("click",click);
  slider.addEventListener("input",seek);
  select.addEventListener("change",load);
  load();
  return ()=>{
    playing(false);
    host.removeEventListener("click",click);
    slider.removeEventListener("input",seek);
    select.removeEventListener("change",load);
  };
}
