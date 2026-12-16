// A player only looks at the simulation. Seeking never reinjects a cell.
export const $ = (selector, root=document) => root.querySelector(selector);
export const $$ = (selector, root=document) => [...root.querySelectorAll(selector)];
export const reduceMotion = matchMedia("(prefers-reduced-motion: reduce)");
const paths = {
  grid:"M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z",
  edit:"M5 15 16 4a2.83 2.83 0 0 1 4 4L9 19l-5 1 1-5Zm9-9 4 4",
  share:"M9 8H5a2 2 0 0 0-2 2v10h18V10a2 2 0 0 0-2-2h-4M12 14V2m-4 4 4-4 4 4",
  link:"M10 13a5 5 0 0 0 7 0l3-3a5 5 0 0 0-7-7l-2 2m2 6a5 5 0 0 0-7 0l-3 3a5 5 0 0 0 7 7l2-2",
  arrow:"M4 12h16m-6-6 6 6-6 6", down:"m6 9 6 6 6-6",
  info:"M12 11v6m0-10v.2M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0",
  restart:"M3 11a9 9 0 1 1 2 7M3 5v6h6",
  prev:"M6 5v14m12-14-9 7 9 7Z",next:"M18 5v14M6 5l9 7-9 7Z",
  back:"m15 5-7 7 7 7",step:"m9 5 7 7-7 7",
  play:"M6 4v16l13-8Z",pause:"M6 5h3v14H6Zm9 0h3v14h-3Z",
  check:"m4 12 5 5L20 6",close:"M6 6l12 12M18 6 6 18",
  zoom:"M16 16l5 5M18 10a8 8 0 1 1-16 0 8 8 0 1 1 16 0M6 10h8m-4-4v8",
  minus:"M5 12h14",plus:"M5 12h14M12 5v14",
  program:"m7 6-6 6 6 6m10-12 6 6-6 6M14 3l-4 18",
  focus:"M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5M9 12h6m-3-3v6",
  expand:"M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5",
  right:"m5 15 7-7 7 7",
};
export function icon(name,size=18) {
  const fill = ["play","pause","prev","next"].includes(name)?"currentColor":"none";
  return '<svg aria-hidden="true" width="'+size+'" height="'+size+'" viewBox="0 0 24 24" stroke="currentColor" stroke-width="1.8" fill="'+fill+'" stroke-linecap="round" stroke-linejoin="round"><path d="'+paths[name]+'"/></svg>';
}
export const pad = n => String(n).padStart(2,"0");
export const clamp = (n,lo,hi) => Math.max(lo,Math.min(hi,n));
const action = (name,label) => '<button class="icon" data-action="'+name+'" aria-label="'+label+'" title="'+label+'">'+icon(name)+'</button>';
export function controls(unit="instruction") {
  return '<div class="controls">'+action("restart","Restart")+
    '<div class="transport">'+action("prev","Previous "+unit)+action("back","Previous tick")+
    '<button class="play" data-action="play" title="Play (space)" aria-label="Play">'+icon("play")+'</button>'+
    action("step","Next tick")+action("next","Next "+unit)+'</div>'+
    '<div class="seek"><input type="range" min="0" value="0" step="1" aria-label="Tick" id="scrub"><div class="markers"></div></div>'+
    '<div class="time"><span>Tick</span> <b id="tick">0</b> / <span id="end"></span></div>'+
    '<label class="speeds"><select aria-label="Playback speed" id="speed">'+
    [0.25,0.5,1,2,4,8].map(r=>'<option '+(r===1?'selected ':'')+'value="'+r+'">'+r+'×</option>').join("")+
    '</select>'+icon("down",14)+'</label></div>';
}
export function stage(key1="Pulse",key2="Register",moving=true) {
  return '<div class="stage"><div class="plot-tools"><div class="legend">'+
    '<span class="cell">Cell 1</span><span class="pulse">'+key1+'</span><span class="data">'+key2+'</span></div>'+
    '<div class="row">'+(moving?'<button class="frame" title="Toggle between physical sites and coordinates following the reader" aria-pressed="false">'+icon("focus",15)+'<span>Physical</span></button>':'')+
    action("minus","Zoom out")+action("plus","Zoom in")+'</div></div>'+
    '<div class="drawing"><canvas id="space" tabindex="0" role="img" aria-label="Rule 30 spacetime. Time moves down. Point to a cell or use arrow keys on the diagram to inspect its parents."></canvas>'+
    '<output class="inspect" hidden></output></div></div>';
}

const colors = {
  watch:["#7c5016","#ffca68"],
  normal:["#13202a","#41d3c4"],
  pulse:["#44335e","#c598ff"],
  data:["#354d28","#aeff6a"],
  next:["#111c25","#288478"],
  nextPulse:["#352b4c","#9573bb"],
  nextData:["#273922","#77ac4c"],
};

export class Player {
  constructor(sim, onChange, tps=10) {
    this.canvas=$("#space");
    this.context=this.canvas.getContext("2d");
    this.drawBox=$(".drawing");
    this.scrub=$("#scrub");
    this.playButton=$(".play");
    this.speed=$("#speed");
    this.onChange=onChange;
    this.tps=tps;
    this.tick=0;
    this.follow=false;
    this.playing=false;
    this.zoom=1;
    this.hotkeys=new AbortController();
    this.resize=new ResizeObserver(()=>this.draw());
    this.resize.observe(this.drawBox);
    this.scrub.oninput=()=>this.seek(+this.scrub.value);
    this.speed.onchange=()=>{this.last=performance.now();};
    this.actions={
      play:()=>this.playing?this.pause():this.play(),restart:()=>this.seek(0),
      back:()=>this.seek(this.tick-1),step:()=>this.seek(this.tick+1),
      prev:()=>this.seek(this.sim.checkpoints.findLast(t=>t<this.tick)??0),
      next:()=>this.seek(this.sim.checkpoints.find(t=>t>this.tick)??this.sim.end),
      minus:()=>this.scale(1/1.28),plus:()=>this.scale(1.28),
    };
    $$("[data-action]").forEach(el=>el.onclick=this.actions[el.dataset.action]);
    const frame=$(".frame");
    if(frame) frame.onclick=()=>{
      this.follow=!this.follow;
      frame.setAttribute("aria-pressed",this.follow);
      $("span",frame).textContent=this.follow?"Aligned":"Physical";
      this.draw();
    };
    this.canvas.onpointermove=e=>this.pointer(e);
    this.canvas.onpointerdown=e=>{this.pause();this.pointer(e);};
    this.canvas.onpointerleave=()=>this.hideInfo();
    this.canvas.onblur=()=>this.hideInfo();
    this.canvas.onkeydown=e=>{
      if (e.key==="Escape") this.hideInfo();
      if (!e.key.startsWith("Arrow")) return;
      e.preventDefault(); e.stopPropagation(); this.pause();
      const at=this.inspected??{t:this.tick,site:Math.floor(this.sim.center(this.tick))};
      const t=clamp(at.t+(e.key==="ArrowDown")-(e.key==="ArrowUp"),0,this.sim.end);
      if (t<this.layout.first||t>=this.layout.last) this.seek(t);
      this.inspect(t,at.site+(e.key==="ArrowRight")-(e.key==="ArrowLeft"));
    };
    window.addEventListener("keydown",e=>{
      if (e.altKey||e.ctrlKey||e.metaKey||$("dialog[open]")||e.target.closest("select,textarea,input,button,a,summary")) return;
      const act={" ": "play",ArrowLeft:e.shiftKey?"prev":"back",ArrowRight:e.shiftKey?"next":"step"}[e.key];
      if(act){e.preventDefault();this.actions[act]();}
    },{signal:this.hotkeys.signal});
    document.addEventListener("visibilitychange",()=>{if(document.hidden)this.pause();},{signal:this.hotkeys.signal});
    this.load(sim);
  }
  load(sim,t=0) {
    this.sim=sim;
    this.scrub.max=sim.end;
    $("#end").textContent=sim.end;
    $(".controls").classList.toggle("long-run",sim.end>=1000);
    const interval=Math.max(sim.ops?.length>12?8:1,Math.ceil(sim.checkpoints.length/96));
    const marks=sim.checkpoints.filter((_,i)=>i%interval===0);
    $(".markers").innerHTML=marks.filter(m=>m>0&&m<sim.end).map(m=>'<i style="left:'+100*m/sim.end+'%"></i>').join("");
    this.seek(t);
  }
  scale(factor) {
    this.zoom=clamp(this.zoom*factor,0.45,2.8);this.hideInfo();
    this.draw();
  }
  pause() {
    if(!this.playing)return;
    this.playing=false;
    cancelAnimationFrame(this.raf);
    this.button();
  }
  play() {
    if(this.playing)return;
    if(this.tick>=this.sim.end)this.seek(0);
    this.hideInfo();
    this.playing=true;
    this.last=performance.now();
    this.button();
    const advance=now=>{
      if(!this.playing)return;
      const ms=1000/(this.tps * Number(this.speed.value));
      const dt=Math.floor((now-this.last)/ms);
      if(dt>0) {
        // On very long runs even a single screen frame can cover thousands
        // of ticks. Let each marked event become visible during playback.
        const stop=this.sim.pauseAtSamples&&this.sim.checkpoints.find(t=>t>this.tick);
        if(stop&&this.tick+dt>=stop){
          this.last=now+this.sim.pauseAtSamples/Number(this.speed.value);
          this.seek(stop,false);
        }else{
          this.last+=dt*ms;
          this.seek(this.tick+dt,false);
        }
      }
      if(this.playing)this.raf=requestAnimationFrame(advance);
    };
    this.raf=requestAnimationFrame(advance);
  }
  button() {
    const label=this.playing?"Pause":this.tick===this.sim.end?"Replay":"Play";
    if(this.playButton.getAttribute("aria-label")!==label) {
      this.playButton.setAttribute("aria-label",label);
      this.playButton.title=label+" (space)";
      this.playButton.innerHTML=icon(this.playing?"pause":"play",20);
    }
  }
  seek(t,stop=true) {
    if(stop)this.pause();
    this.inspected=null;
    $(".inspect").hidden=true;
    this.tick=clamp(Math.round(t),0,this.sim.end);
    if(this.tick===this.sim.end)this.pause();
    this.button();
    this.scrub.value=this.tick;
    this.scrub.style.setProperty("--pct",this.tick*100/this.sim.end+"%");
    $("#tick").textContent=this.tick;
    for(const a of ["prev","back","step","next"]) {
      $('[data-action="'+a+'"]').disabled=["prev","back"].includes(a)?this.tick===0:this.tick===this.sim.end;
    }
    this.draw();
    this.onChange(this.sim,this.tick);
  }
  dispose() {
    this.pause();this.resize.disconnect();this.hotkeys.abort();
  }
  hideInfo(){
    this.inspected=null; $(".inspect").hidden=true;this.draw();
  }
  pointer(event) {
    if(!this.layout)return;
    const {left,top}=this.canvas.getBoundingClientRect();
    const {x0,y0,cw,ch,first,last,cols,start}=this.layout;
    const t=first+Math.floor((event.clientY-top-y0)/ch), i=Math.floor((event.clientX-left-x0)/cw);
    if(t<first||t>=last||i<0||i>=cols)return this.hideInfo();
    this.inspect(t,start(t)+i);
  }
  inspect(t,site) {
    const {cols,start}=this.layout;
    site=clamp(site,start(t),start(t)+cols-1);
    this.inspected={t,site};
    const text=$(".inspect");
    text.hidden=false;
    const parents=t?Array.from(this.sim.read(t-1,site-1,3)):[];
    const flip=this.sim.flips?.get(t-1);
    const edits=Array.isArray(flip)?flip:flip===undefined?[]:[flip];
    const changed=edits.some(x=>Math.abs(x-site)<=1);
    for(const x of edits)if(Math.abs(x-site)<=1)parents[x-site+1]^=1;
    const [a,b,c]=parents;
    text.textContent="t "+t+" · site "+site+"    "+(t?a+" XOR ("+b+" OR "+c+") = ":"seed = ")+this.sim.cell(t,site)+(changed?" · after flip":"");
    text.style.top=t<this.layout.first+this.layout.count/2?"auto":"8px";
    text.style.bottom=t<this.layout.first+this.layout.count/2?"8px":"auto";
    this.draw();
  }
  draw() {
    const canvas=this.canvas,ctx=this.context;
    const w=this.drawBox.clientWidth, h=this.drawBox.clientHeight;
    if(!w||!h)return;
    const dpr=window.devicePixelRatio||1;
    if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)) {
      canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);
    }
    ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);
    const sim=this.sim, tick=this.tick;
    const watch=sim.watchWindow?.(tick);
    const gutter=Math.max(w<460 && sim.end<1000?34:46,12+7*String(sim.end).length);
    const short=sim.end<18;
    const fit=sim.span>100?(w-gutter-14)/sim.span:short?Math.min(31,(w-gutter-14)/19):w<500?6:8;
    const cw=Math.max(sim.maxCols?(w-gutter-10)/sim.maxCols:0,(w-gutter-14)/(sim.span>100?sim.span*1.5:280),fit*this.zoom);
    const ch=Math.max(sim.maxRows?h/sim.maxRows:0,Math.min(Math.max(2.5,cw),Math.max(13,(h-16)/(sim.end+1))));
    const cols=Math.floor((w-gutter-10)/cw);
    const axis=sim.siteAxis?22:0;
    const count=Math.max(1,Math.min(sim.end+1,Math.floor((h-14-axis)/ch)));
    const first=clamp(tick-Math.floor(count*.65),0,sim.end-count+1), last=first+count;
    const x0=gutter+(w-gutter-10-cols*cw)/2, y0=(h+axis-count*ch)/2;
    const start=t=>Math.floor(sim.center(this.follow?t:tick))-Math.floor(cols/2);
    this.layout={first,last,x0,y0,cw,ch,cols,count,start};
    const step=ch>19?1:ch>9?4:ch>5?8:16;
    const gap=cw<3?0:cw<6?.8:cw>=16?2:1.4;
    const hot=y0+(tick-first)*ch;
    ctx.fillStyle="#baff5a13";ctx.fillRect(x0,hot,w-x0,ch);
    ctx.textAlign="right";ctx.textBaseline="middle";ctx.font="11px Plex,monospace";
    if(axis){
      ctx.fillStyle="#a3b4c1";ctx.fillText("Site",x0-10,y0-14);
      ctx.textAlign="center";
      const every=Math.max(cw>=14?3:cw>=6?6:cw>=3?12:24,Math.ceil((9+7*String(Math.abs(start(tick))+cols).length)/cw));
      for(let i=1;i<cols-1;i++){
        const j=start(tick)+i;
        if(j%every)continue;
        ctx.fillStyle=j?"#a3b4c1":"#ffffff";
        ctx.fillText(j,x0+i*cw+(cw-gap)/2,y0-14);
      }
      ctx.textAlign="right";
    }
    for (let t=first;t<last;++t) {
      const py=y0+(t-first)*ch;
      const future=t>tick;
      const regions=sim.regions(t);
      const from=start(t);
      if(t===tick||(!(t%step)&&Math.abs(t-tick)*ch>14)){
        ctx.fillStyle=t===tick?"#b0ff67":"#8394a1";ctx.fillText(t,x0-11,py+ch/2);
      }
      for(let i=0;i<cols;++i) {
        const site=from+i, bit=sim.cell(t,site);
        let palette=future?colors.next:colors.normal;
        for (const [lo,n,k] of regions) {
          if(site>=lo&&site<lo+n) {
            palette=k==="pulse"?(future?colors.nextPulse:colors.pulse):(future?colors.nextData:colors.data);
            break;
          }
        }
        // Mark one physical column even when the view follows a moving packet.
        const marked=watch&&t>=watch.first&&t<=tick&&(!watch.lag||(tick-t)%watch.lag===0)&&site===watch.site;
        if(marked)palette=colors.watch;
        const px=x0+i*cw;
        ctx.fillStyle=palette[bit];ctx.fillRect(px,py,cw-gap,ch-gap);
        if(cw>=16&&ch>=14){
          ctx.fillStyle=bit?"#091718":"#ccd6db";ctx.textAlign="center";
          ctx.fillText(bit,px+(cw-gap)/2,py+(ch-gap)/2);ctx.textAlign="right";
        }
        if(marked){
          ctx.strokeStyle="#ffca68";ctx.lineWidth=1;
          ctx.strokeRect(px-.4,py-.4,cw-gap+.8,ch-gap+.8);
        }
        if(this.inspected) {
          const s=this.inspected;
          if((s.t===t && s.site===site)||(s.t===t+1&&Math.abs(s.site-site)<=1)){
            ctx.strokeStyle="#fff";ctx.lineWidth=1.5;ctx.strokeRect(px,py,cw-gap,ch-gap);
          }
        }
      }
    }
    ctx.fillStyle="#b0ff67";
    ctx.beginPath();ctx.moveTo(x0-8,hot+ch/2-5);ctx.lineTo(x0-8,hot+ch/2+5);ctx.lineTo(x0-2,hot+ch/2);ctx.fill();
    ctx.strokeStyle="#b0ff67bb";ctx.lineWidth=1;
    ctx.beginPath();ctx.moveTo(x0,hot+ch-gap/2);ctx.lineTo(x0+cols*cw,hot+ch-gap/2);ctx.stroke();
  }
}
