import {Player,stage,controls,icon} from "./player.mjs";

export const count=n=>n.toLocaleString("en-US");
export function programPanel(side,physical=false){
  return `<section class="bench run-player" aria-label="Full program playback">
    <div class="bar"><h2>${physical?"Rule 30 execution":"Rule 30 with external reader"}</h2><div class="run-top"><span id="run-status"></span>
      <button class="outline" id="run-play" type="button">${icon("play",14)}Play</button></div></div>
    <div class="workspace">
      ${stage(physical?"Signal":"Read block",physical?"Detector":"Read site",!physical)}
      <aside class="monitor run-monitor">
        ${side}
        ${physical?"":`<div class="run-read">
          <h3>Reader · <span id="run-read-kind"></span></h3>
          <div id="run-read-bits"></div><small id="run-read-info"></small>
        </div>`}
      </aside>
    </div>
    ${controls(physical?"event":"instruction")}
    <div class="run-caption" id="run-caption"></div>
  </section>`;
}

// A tick can change without moving to the next instruction. Redraw the
// queue and the source trace only at instruction boundaries.
export function programPlayer(root,change){
  const get=id=>root.querySelector("#"+id);
  let player,last=-1;
  const button=get("run-play");
  const play=root.querySelector('[data-action="play"]');
  const setButton=()=>{
    const label=play.getAttribute("aria-label");
    button.innerHTML=icon(label==="Pause"?"pause":label==="Replay"?"restart":"play",14)+label;
  };
  const observer=new MutationObserver(setButton);
  observer.observe(play,{attributes:true,attributeFilter:["aria-label"]});
  button.onclick=()=>play.click();
  function refresh(s,t){
    const k=s.index(t),p=s.sample?.(t);
    if(p){
      const finished=s.stride===17&&t===s.end&&p.tick>s.end;
      get("run-caption").textContent=finished?
        (p.name==="Idle tile"?"Queue empty. The external reader has stopped. Rule 30 continues.":"End of this preview. The queue is still active."):`${p.name} · site ${count(p.site)} at tick ${count(p.tick)} · ${p.tick>t?"upcoming read":"bit "+p.value}`;
      const taps=s.probes(t).filter(x=>x.tick===p.tick);
      const available=p.tick<=t;
      const group=taps.length>12?[...taps.slice(0,8),null,...taps.slice(-3)]:taps;
      get("run-read-kind").textContent=finished?"End of replay":p.name;
      get("run-read-bits").innerHTML=finished?"":group.map(x=>x?`<span title="${x.name} · site ${count(x.site)}">${available?x.value:"·"}</span>`:"…").join("");
      get("run-read-info").textContent=finished?"No more scheduled reads.":`${available?"Read":"Next read"} at tick ${count(p.tick)} · ${taps.length} ${taps.length===1?"cell":"cells"}`;
      get("run-status").textContent=`${count(k)} / ${count(s.index(s.end))} ${s.stride===17?"commands":"steps"}`;
    }
    if(s.stride>17&&k===s.index(s.end)&&p.name==="Stop bit"&&p.value===1){
      get("cm-status").textContent=t<p.tick?"At STOP":"Halted";
    }
    if(k!==last||!s.sample){
      last=k;
      change(k,t,s);
      if(s.stride>17&&p.name==="Stop bit"&&p.value===1&&t<p.tick)get("cm-status").textContent="At STOP";
    }
  }
  return {
    load(s,rate,t=0){
      last=-1;
      if(player){player.tps=rate;player.load(s,t);}
      else{
        player=new Player(s,refresh,rate);
        if(t)player.seek(t);
      }
    },
    tick(){return player?.tick??0;},
    seek(t){player.seek(t);},
    pause(){player?.pause();},
    dispose(){observer.disconnect();player?.dispose();}
  };
}
const shortWord=w=>w.length>18?w.slice(0,8)+"…"+w.slice(-6):w||"∅";
export const ruleMonitor=`<div class="run-code">
    <div class="bb-head"><h3>Cyclic instructions</h3><b id="run-phase"></b></div>
    <div id="run-rules"></div>
    <div id="run-command"></div>
  </div>`;
export function showRules(root,rules,q,jump){
  const list=root.querySelector("#run-rules");
  list.innerHTML=rules.map((w,i)=>`<${jump?"button":"div"} class="um-line ${q.head&&i===q.phase?"here":""}" title="Rule ${i} · append ${w||"nothing"} on 1"${jump?` data-phase="${i}"`:""}>
    <span>${i}</span><code>${shortWord(w)}</code></${jump?"button":"div"}>`).join("");
  root.querySelector("#run-phase").textContent=q.head?"Phase "+q.phase:"Halted";
  root.querySelector("#run-command").textContent=q.head?
    `Read ${q.head} · ${q.append?"write "+shortWord(q.append):"no write"}`:"Empty queue";
}
export const liveStrip=`<div class="run-live">
    <div class="bb-head"><h3 id="run-queue-title">Live queue</h3><b id="run-size"></b></div>
    <div id="run-data"></div>
    <div id="run-explain"></div>
  </div>`;
export function showQueue(root,q,description){
  const length=q.data?.length??q.length;
  const slice=(start,n)=>q.data!==undefined?q.data.slice(start,start+n):q.slice(start,n);
  const cells=(start,n)=>Array.from(slice(start,n),(b,i)=>`<b class="${!start&&!i?"first":""}" title="Position ${count(start+i)}">${b}</b>`).join("");
  root.querySelector("#run-data").innerHTML=!length?'<span class="bb-empty">Empty</span>':
    length<=20?cells(0,length):cells(0,10)+`<span>+${count(length-20)}</span>`+cells(length-10,10);
  root.querySelector("#run-size").textContent=`${count(length)} ${length===1?"bit":"bits"}`;
  root.querySelector("#run-explain").textContent=description;
}
// Keep the tick and instruction transports in sync without restarting a
// half-finished instruction every time the player repaints.
export function linkProgram(main,command,stopExtra){
  let updating=false,sim;
  const view=programPlayer(main,k=>{
    if(updating||k===command.value)return;
    updating=true;
    try{command.jump(k);}finally{updating=false;}
  });
  const pause=()=>{command.pause();stopExtra();};
  for(const name of ["pointerdown","keydown","input"])main.querySelector(".run-player").addEventListener(name,pause);
  const time=k=>k&&k===sim.index(sim.end)?sim.end:k*sim.stride;
  return {...view,
    start(orbit,k,end,rate,tick){
      sim=orbit;
      updating=true;
      try{
        command.start(k,end);
        const t=Number(tick);
        view.load(sim,rate,tick!=null&&Number.isSafeInteger(t)&&t>=0&&t<=sim.end&&sim.index(t)===command.value?t:time(command.value));
      }finally{updating=false;}
    },
    sync(k){if(!updating&&sim)view.seek(time(k));},
    position(){return view.tick()===time(command.value)?{}:{tick:view.tick()};}
  };
}
