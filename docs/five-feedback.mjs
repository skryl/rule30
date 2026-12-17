// The reader below obtains every head and write from one unedited Rule 30
// row. This demonstration starts at the register seed, outside its guard.
import {bobbin} from "./bobbin-machine.mjs";
import {tagReader,traceWindow,mid,cols} from "./moving-reader.mjs";

// Regenerate the fixed plate and command offsets with python3 scripts/site/five-feedback.py.
// BEGIN register recipe
const plate=
  "34343413413131201021240241211124124112410121001141233413434323232343432323432"+
  "23010012012101441112213304040131223230134401212400111012401201241121244102123"+
  "23013432323432123340400101234113222402244300404123343240440232441211012114141"+
  "01410121410124101012410121440122232424024343404042230112412410101212343012124"+
  "12121010011404023013401224404340433121023211134341133234323234321322444010124"+
  "12230123413224024240124100211223121223413343413323434334334341311233340303040"+
  "40101304000232301323232300122240301012100233440430104122323023034134341123213"+
  "132244011241100134123004444012100124414121121012100134340234040404343434040";
const phases=[0,4,2,0];
const low=[808,754,686,708];
const high=[18533,18534,18501,18463];
const writer=[[18572,18577,18577,18550],[18567,18576,18562,18563],[18504,18588,18515,18539],[18567,18501,18590,18531]];
// END register recipe

const pairs=["00","01","10","11"];
const [,Y,X]=bobbin;
const drum=[Array.from(plate,c=>bobbin[c]).join("")];
for(const p of phases.slice(0,3)){
  drum.push(Array.from(drum.at(-1),(c,j)=>+c?bobbin[(p+j)%5]:"").join(""));
}

export function registerSeed(pair){
  if(!pairs.includes(pair))throw RangeError("Choose a two-bit register.");
  const [a,b]=Array.from(pair,Number);
  const [w,x,y,z]=drum,rotor=w+z+y+x;
  const copies=(bit,word,n)=>(bit?word:"00000").repeat(n);
  return copies(b,Y,2)+w+copies(a,X,2030)+copies(b,X,45)+z+y+x+
    copies(b,Y,433)+rotor+copies(!a,Y,2030)+copies(!b,Y,480)+w+z+y;
}

function check(condition){
  if(!condition)throw Error("The five-rule replay disagrees with the register construction.");
}

// Permanent command numbers double as queue addresses. Before command k
// the live queue occupies [k,tail[k]). Compare every tile read to a second,
// ordinary FIFO executing the five cyclic rules.
export function replay(pair){
  const seed=registerSeed(pair),reader=tagReader(seed,bobbin);
  check(reader.initial===seed);
  const fifo=[...seed],tail=[seed.length],starts=[0];
  // The load, four consecutive generated sweeps, then one more for returns.
  for(let n=0;n<6;n++){
    const end=fifo.length;
    for(let k=starts[n];k<end;k++){
      const {head,output}=reader.advance(k);
      const expected=fifo[k]==="1"?bobbin[k%5]:"";
      check(head===fifo[k]&&output===expected);
      for(const bit of expected)fifo.push(bit);
      tail.push(fifo.length);
    }
    starts.push(end);
  }
  const bits=fifo.join(""),end=starts.at(-1)-1;
  function at(k){
    if(!Number.isInteger(k)||k<0||k>end)throw RangeError("Command outside this replay.");
    const n=starts.findLastIndex(t=>t<=k);
    return {k,phase:k%5,n,offset:k-starts[n],head:bits[k],data:bits.slice(k,tail[k]),
      append:bits.slice(tail[k],tail[k+1]),tail:tail[k]};
  }
  function observe(k){
    const q=at(k),data=reader.observe(k,q.data.length);
    check(String(data.list[0].value)===q.head);
    check(data.list.slice(1).map(p=>p.value).join("")===(q.append||"0".repeat(bobbin[q.phase].length)));
    return data;
  }
  check(at(starts[1]).data===at(starts[5]).data&&starts[1]%5===starts[5]%5);
  const value=n=>bits[starts[n]+high[n%4]]+bits[starts[n]+low[n%4]];
  const sweeps=[1,2,3,4].map(n=>{
    const i=n%4,base=starts[n],next=starts[n+1],a=base+high[i],b=base+low[i];
    const send=base+writer[i][pairs.indexOf(pair)],packet=at(send).append;
    check(base%5===phases[i]&&a%5===3&&b%5===3&&b<a&&a<send);
    check(packet.includes("1")&&packet.indexOf("1")===packet.lastIndexOf("1"));
    // This particular 1 is behind every prior queue entry plus any
    // leading zeros of its own packet. No search for a matching 1.
    const receive=tail[send]+packet.indexOf("1");
    const sum=Number(bits[b])+Number(bits[a]),reply=at(receive);
    check(receive===next+high[(i+1)%4]+sum-1&&reply.head==="1"&&reply.phase===2+sum);
    check(value(n)===pairs[(pairs.indexOf(pair)+n-1)%4]&&value(n+1)===pairs[(pairs.indexOf(value(n))+1)%4]);
    return {n,current:value(n),next:value(n+1),sum,events:[b,a,send,receive],
      packet,reply:reply.append,phase:reply.phase};
  });
  return {seed,starts,end,at,observe,sweeps};
}

const fmt=n=>n.toLocaleString("en-US");
const label=["Low bit","High bit","Send","Return"];
const link="https://github.com/skryl/rule30/blob/main/";
const buttons=(group,items)=>items.map((s,i)=>
  `<button type="button" data-ff-${group}="${i}" aria-pressed="false">${s}</button>`).join("");

export function markup(){
  return `<section class="card ff-panel" aria-labelledby="ff-title">
    <div class="ff-line">
      <h2 id="ff-title">Two bits steer the next write</h2>
      <div class="ff-pairs" role="group" aria-label="Initial register">
        <span>Initial pair</span>${buttons("pair",pairs)}
      </div>
    </div>
    <p>Each sweep adds one to the pair, wrapping from 11 to 00. Pick a sweep and follow a single 1 from the back of the queue to the front.</p>
    <div class="ff-steps ff-sweeps" role="group" aria-label="Choose a sweep">
      ${buttons("sweep",pairs.map((_,i)=>`<span>Sweep ${i+1}</span><b></b>`))}
    </div>
    <div class="ff-line">
      <h3>Follow one bit</h3>
      <button type="button" class="outline" id="ff-play">Play four events</button>
    </div>
    <div class="ff-steps ff-events" role="group" aria-label="Jump to a command">
      ${buttons("event",label.map(s=>`<span>${s}</span><b></b><small></small>`))}
    </div>
    <p id="ff-route"></p>
    <div class="ff-body">
      <div class="ff-queue">
        <div class="ff-line"><h3>Live queue</h3><span id="ff-pos"></span></div>
        <div class="ff-inset">
          <div class="ff-line"><span>Head</span><span id="ff-width"></span><span>Tail</span></div>
          <div class="ff-strip" id="ff-before"></div>
          <div id="ff-action" aria-live="polite"></div>
          <div class="ff-strip" id="ff-after"></div>
          <div class="ff-line"><span>After command</span><span id="ff-next"></span></div>
        </div>
        <div class="ff-key"><span>Head</span><span>New write</span><span>Tracked 1</span></div>
        <div class="ff-seek">
          <button type="button" id="ff-first" aria-label="Jump to command zero" title="Jump to command zero">Start</button>
          <button type="button" id="ff-back" aria-label="Previous command">−1</button>
          <button type="button" id="ff-step" aria-label="Next command">+1</button>
          <label>Command <input type="number" id="ff-cmd" min="0" step="1"></label>
          <input type="range" id="ff-seek" min="0" step="1" aria-label="Seek command">
        </div>
        <p id="ff-track"></p>
        <div class="ff-line"><h3>Five cyclic rules</h3><span>Append on 1</span></div>
        <div class="ff-rules">${bobbin.map((s,j)=>`<div><span>Phase ${j}</span><b>${s}</b></div>`).join("")}</div>
        <p>On 0, append nothing. Advance the phase after either bit. Each sweep consumes exactly the bits present at its start.</p>
      </div>
      <div class="ff-read">
        <div class="ff-line"><h3>Rule 30 cells</h3><span>Moving reader</span></div>
        <div class="ff-line ff-pin">
          <select id="ff-probe" aria-label="Choose a Rule 30 read"></select>
          <output id="ff-value"></output>
        </div>
        <canvas id="ff-cells" width="980" height="360" role="img"></canvas>
        <div class="ff-line ff-axes"><span id="ff-left"></span><span>Time ↓</span><span id="ff-right"></span></div>
        <div class="ff-scan">
          <label for="ff-tick" id="ff-time"></label>
          <input type="range" id="ff-tick" min="0" max="17" step="1" aria-label="Local Rule 30 tick">
          <button type="button" id="ff-sample">Read tick</button>
        </div>
        <p id="ff-note"></p>
        <p>The browser evolves 17 ticks of Rule 30 around the outlined sample. The external reader tracks addresses and phases. All 256,357 commands agree with an independent queue replay.</p>
      </div>
    </div>
    <details>
      <summary>How does the feedback work?</summary>
      <p>In phase 3, a 1 adds a single zero to the queue. Each set bit in the pair delays the returning 1 by one command. It reaches phase 2, 3 or 4 and writes <code>01000</code>, <code>0</code> or <code>00110</code>. The next high bit is the XOR of the two operands. The low bit flips.</p>
      <p>Compare initial pairs 01 and 10 on sweep 4. Both send <code>01000</code> at command 193,637. Its 1 returns at command 234,222 or 234,223. This one-command difference changes the write.</p>
      <p>The 53,179-bit input loads the register. Command zero starts that load. After four more sweeps the entire queue and phase repeat, 162,510 commands apart. You can inspect every command from the load through sweep 5.</p>
      <p>One unchanged Rule 30 row supplies the head at local tick 6 and the program bits at tick 12. Each cell follows <code>left XOR (center OR right)</code>. An external reader stores the queue of cell addresses, advances the phase and checks for an empty queue. The fixed alarm in the proof uses a separate installation. This repeating run never halts.</p>
      <div class="ff-links"><a class="source" href="${link}research/bobbin/shunt/README.md">Feedback proof →</a>
        <a class="source" href="${link}Rule30/HiddenTile.lean">Moving tiles in Lean →</a></div>
    </details>
  </section>`;
}

function strip(data,start,tail,tracked,count){
  function bit(i){
    const j=start+i;
    const cls=(i===0?" ff-front":"")+(j>=tail?" ff-added":"")+(j===tracked?" ff-mark":"");
    return `<b class="${cls.trim()}">${data[i]}</b>`;
  }
  const first=Array.from({length:count},(_,i)=>bit(i)).join("");
  const last=Array.from({length:5},(_,i)=>bit(data.length-5+i)).join("");
  const hidden=data.length-count-5;
  return first+`<span aria-label="${fmt(hidden)} bits omitted" title="${fmt(hidden)} bits omitted">…</span>`+last;
}

export function mount(root){
  const panel=root.querySelector(".ff-panel");
  if(!panel)return;
  const el=id=>panel.querySelector("#ff-"+id);
  const group=key=>Array.from(panel.querySelectorAll(`[data-ff-${key}]`));
  const inputs=group("pair"),sweeps=group("sweep"),events=group("event");
  const rules=panel.querySelectorAll(".ff-rules div");
  const canvas=el("cells"),ctx=canvas.getContext("2d"),picker=el("probe");
  const controller=new AbortController();
  const on=(node,key,fn)=>node.addEventListener(key,fn,{signal:controller.signal});
  const click=(node,fn)=>on(node,"click",fn);
  const mark=(nodes,index)=>nodes.forEach((node,i)=>node.setAttribute("aria-pressed",i===index));
  let run,selected=3,cmd=0,record,probe,trace,timer=null;

  function pause(){
    if(timer!==null)clearInterval(timer);
    timer=null;
    el("play").textContent="Play four events";
  }
  function paint(tick){
    el("tick").value=tick;
    el("tick").style.setProperty("--pct",100*tick/17+"%");
    el("time").textContent="Tick "+fmt(trace.start+tick);
    ctx.fillStyle="#0b1219";
    ctx.fillRect(0,0,canvas.width,canvas.height);
    trace.rows.forEach((row,t)=>{
      ctx.globalAlpha=t>tick?0.27:1;
      row.forEach((b,i)=>{
        ctx.fillStyle=t===tick?(b?"#61e4d4":"#22514f"):(b?"#adbfcb":"#1a2833");
        ctx.fillRect(i*20+1,t*20+1,18,18);
      });
    });
    ctx.globalAlpha=1;
    ctx.lineWidth=4;
    ctx.strokeStyle="#adf86b";
    ctx.strokeRect(mid*20-1,probe.phase*20-1,22,22);
    canvas.setAttribute("aria-label",`${probe.name} is ${probe.value} at site ${probe.site}, tick ${probe.tick}. Time runs down. Tick ${trace.start+tick} is highlighted.`);
  }
  function read(){
    probe=record.list[picker.selectedIndex];
    trace=traceWindow(record.rom,probe);
    el("value").textContent="Site "+fmt(probe.site)+" · "+probe.value;
    el("left").textContent=fmt(trace.left);
    el("right").textContent=fmt(trace.left+cols-1);
    const purpose=picker.selectedIndex===0?"Read the queue head":probe.name.startsWith("Masked")?
      "Sample a masked site without writing":"Read bit "+picker.selectedIndex+" of the write";
    el("note").textContent=`${purpose} at tick ${fmt(probe.tick)}, site ${fmt(probe.site)}.`;
    paint(probe.phase);
  }
  function seek(k){
    cmd=Math.max(0,Math.min(Math.trunc(k)||0,run.end));
    const q=run.at(cmd),s=run.sweeps[selected],target=s.events[3],send=s.events[2];
    mark(events,s.events.indexOf(cmd));
    el("cmd").value=el("seek").value=cmd;
    el("seek").style.setProperty("--pct",100*cmd/run.end+"%");
    el("first").disabled=el("back").disabled=cmd===0;
    el("step").disabled=cmd===run.end;
    el("pos").textContent=(q.n?"Sweep "+q.n:"Load")+" · offset "+fmt(q.offset);
    el("width").textContent=fmt(q.data.length)+" bits";
    el("next").textContent=fmt(q.data.length-1+q.append.length)+" bits";
    el("action").textContent=`Phase ${q.phase} · read ${q.head} · ${q.append?"append "+q.append:"no write"}`;
    el("before").innerHTML=strip(q.data,cmd,q.tail,target,7);
    el("after").innerHTML=strip(q.data.slice(1)+q.append,cmd+1,q.tail,target,7);
    el("track").textContent=cmd<send?`The tracked 1 will enter the queue in ${fmt(send-cmd)} more commands.`:
      cmd===send?`The tracked 1 joins the tail with ${fmt(target-cmd-1)} bits ahead of it.`:
      cmd<target?`There ${target-cmd===1?"is 1 bit":"are "+fmt(target-cmd)+" bits"} ahead of the tracked 1.`:
      cmd===target?`The tracked 1 reaches the head and writes ${q.append}.`:
      `The tracked 1 returned at command ${fmt(target)}.`;
    rules.forEach((rule,i)=>{
      if(i===q.phase)rule.setAttribute("aria-current","true");
      else rule.removeAttribute("aria-current");
    });
    record=run.observe(cmd);
    const desired=picker.selectedIndex;
    picker.replaceChildren(...record.list.map(p=>new Option(p.name+" · "+p.value)));
    picker.selectedIndex=desired>=0&&desired<record.list.length?desired:0;
    read();
  }
  function choose(n,event){
    pause();
    selected=n;
    const s=run.sweeps[n],values=[s.current[1],s.current[0],s.packet,s.reply];
    mark(sweeps,n);
    events.forEach((button,i)=>{
      button.querySelector("b").textContent=values[i];
      button.querySelector("small").textContent=fmt(s.events[i]);
      button.setAttribute("aria-label",label[i]+" "+values[i]+" at command "+fmt(s.events[i]));
    });
    const delay=["Neither bit writes.","Only the low bit adds a zero.","Only the high bit adds a zero.","Both bits add a zero each."][pairs.indexOf(s.current)];
    el("route").innerHTML=`${delay} The 1 returns in <strong>phase ${s.phase}</strong> and writes <code>${s.reply}</code> on sweep ${s.n+1}.`;
    picker.selectedIndex=0;
    seek(s.events[event]);
  }
  function load(index){
    pause();
    const event=run?.sweeps[selected].events.indexOf(cmd)??3;
    if(run?.sweeps[0].current!==pairs[index])run=replay(pairs[index]);
    mark(inputs,index);
    el("cmd").max=el("seek").max=run.end;
    sweeps.forEach((button,i)=>{
      const s=run.sweeps[i];
      button.querySelector("b").textContent=s.current+" → "+s.next;
    });
    choose(selected,event<0?3:event);
  }
  inputs.forEach((button,i)=>click(button,()=>load(i)));
  sweeps.forEach((button,i)=>click(button,()=>choose(i,3)));
  events.forEach((button,i)=>click(button,()=>choose(selected,i)));
  click(el("play"),()=>{
    if(timer!==null)return pause();
    let i=0;
    picker.selectedIndex=0;
    seek(run.sweeps[selected].events[i]);
    el("play").textContent="Stop";
    timer=setInterval(()=>{
      seek(run.sweeps[selected].events[++i]);
      if(i===3)pause();
    },1300);
  });
  for(const [id,value] of [["first",0],["back",-1],["step",1]]){
    click(el(id),()=>{pause();seek(value?cmd+value:0);});
  }
  on(el("seek"),"input",()=>{pause();seek(+el("seek").value);});
  on(el("cmd"),"change",()=>{pause();seek(+el("cmd").value);});
  on(el("cmd"),"keydown",e=>{if(e.key==="Enter"){pause();seek(+el("cmd").value);}});
  on(picker,"change",()=>{pause();read();});
  on(el("tick"),"input",()=>{pause();paint(+el("tick").value);});
  click(el("sample"),()=>{pause();paint(probe.phase);});
  load(1);
  return ()=>{pause();controller.abort();};
}
