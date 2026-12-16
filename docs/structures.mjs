import {finder,bindList,normalize,words,includes,asText} from "./finder.mjs";
import {icon} from "./player.mjs";
import {terms,topics} from "./structure-terms.mjs";
import {studies} from "./structure-studies.mjs";
import {labRun,sampleStructure,previewScales,previewWindow} from "./structure-scenes.mjs";
import {circuitSections} from "./catalog.mjs";
import {experiments} from "./research.mjs";

const source=file=>"https://github.com/skryl/rule30/blob/main/"+file+".md";
const byId=new Map(terms.map(t=>[t.id,t]));
const corpus=terms.map(item=>{
  const {name,meaning,watch,aliases,topic,scene,sites,file}=item;
  return {item,key:normalize(name),text:normalize([name,topics[topic],meaning,watch,aliases,scene,sites.join(" "),file].join(" "))};
});
function search(q,topic){
  const keys=words(q),query=normalize(q);
  const rank=t=>!query?0:t.key===query?0:t.key.startsWith(query)?1:includes(t.key,keys)?2:
    includes(normalize(t.item.aliases),keys)?3:4;
  return corpus.filter(t=>(!topic||topic===t.item.topic)&&includes(t.text,keys))
    .sort((a,b)=>rank(a)-rank(b)).map(t=>t.item);
}

// Keep a sparse, distant pair of heads readable by omitting only the
// middle of the view. No simulated sites are moved or joined together.
function paint(canvas,s,term,tick,zoom){
  const scale=window.devicePixelRatio||1,W=canvas.clientWidth,H=canvas.clientHeight;
  if(!(W&&H))return;
  canvas.width=Math.round(W*scale);canvas.height=Math.round(H*scale);
  const ctx=canvas.getContext("2d");
  ctx.scale(scale,scale);
  const {left}=s;
  const {first,last,rows,xs}=previewWindow(s,term.sites,tick,zoom);
  const margin=String(s.last).length*7+14;
  const dx=(W-margin-13)/xs.length,dy=(H-42)/rows.length,y0=27,here=tick-first;
  const x=i=>margin+i*dx,y=j=>y0+j*dy;
  const probes=new Set(term.sites);
  const inputs=new Set(term.sites.flatMap(site=>[site-1,site,site+1]));
  const inset=Math.min(1.05,dx*.1,dy*.13);
  const format=v=>String(v).replace("-","−");
  ctx.font='11px Plex,monospace';
  ctx.fillStyle="#91a4b5";ctx.textAlign="left";
  ctx.fillText(format(left+xs[0]),margin,14);
  ctx.textAlign="right";
  ctx.fillText(format(left+xs.at(-1)),W-13,14);
  ctx.textAlign="center";ctx.fillText("Site →",(W+margin)/2,14);
  const gap=xs.indexOf(-1);
  if(gap>=0){
    ctx.fillStyle="#293742";ctx.fillRect(x(gap),y0,dx*3,rows.length*dy);
    ctx.fillStyle="#cbd7de";ctx.fillText("⋯",x(gap+1.5),y(rows.length/2));
  }
  // Point at each run of consecutive watched sites. The pointer and
  // boundary lines are visible even if every bit in the run is zero.
  for(let i=0;i<xs.length;i++){
    if(xs[i]<0||!probes.has(left+xs[i]))continue;
    const a=i;
    while(xs[i+1]>=0&&probes.has(left+xs[i+1]))i++;
    const center=(x(a)+x(i+1))/2;
    ctx.fillStyle="#cfacff";ctx.beginPath();
    ctx.moveTo(center-5,y0-9);ctx.lineTo(center+5,y0-9);ctx.lineTo(center,y0-2);ctx.fill();
    ctx.fillStyle="#956ecc";
    for(const edge of [x(a),x(i+1)])ctx.fillRect(edge-.7,y0,1.4,y(rows.length)-y0);
  }
  for(let j=0;j<rows.length;j++){
    const now=j===here;
    for(let i=0;i<xs.length;i++){
      if(xs[i]<0)continue;
      const site=left+xs[i],watch=probes.has(site),high=rows[j][xs[i]]==="1";
      const read=now&&watch,parent=j===here-1&&inputs.has(site);
      ctx.globalAlpha=j>here?(watch ? .54 : .21):1;
      ctx.fillStyle=read?(high?"#baff77":"#28562a"):
        parent?(high?"#ffca68":"#714520"):
        watch?(high?"#c5a3ff":"#4c366c"):
        now?(high?"#a5e6ed":"#21414b"):(high?"#5995a5":"#14212b");
      ctx.fillRect(x(i)+inset,y(j)+inset,dx-2*inset,dy-2*inset);
      if((read||parent)&&dx>=4&&dy>=4){
        ctx.strokeStyle=read?"#beff84":"#ffd189";
        ctx.lineWidth=1;
        ctx.strokeRect(x(i)+.5,y(j)+.5,dx-1,dy-1);
        if(dx>=9&&dy>=12){
          ctx.fillStyle=high?"#081015":"#ffffff";
          ctx.fillText(high?"1":"0",x(i+.5),y(j+.5)+3.8);
        }
      }
    }
  }
  ctx.globalAlpha=1;
  ctx.strokeStyle="#b1f667";ctx.lineWidth=1.2;
  if(dy>=4)ctx.strokeRect(margin-1,y(here),W-12-margin,dy);
  else{
    // At fit scale on long traces, a border would cover the actual bits.
    ctx.fillStyle="#b1f667";ctx.fillRect(margin-4,y(here),4,dy);
    ctx.fillRect(W-12,y(here),4,dy);
  }
  ctx.fillStyle="#b1f667";ctx.textAlign="right";
  ctx.fillText(String(tick),margin-7,(y(here)+y(here+1))/2+4);
  ctx.fillStyle="#91a4b5";
  if(y(here)-y0>13)ctx.fillText(String(first),margin-7,y0+10);
  if(y(rows.length)-y(here+1)>13)ctx.fillText(String(last),margin-7,y(rows.length)-1);
  ctx.textAlign="left";ctx.fillText("t ↓",5,14);
  canvas.setAttribute("aria-label","Rule 30 from tick "+first+" through "+last+
    ". Watched sites "+term.sites.join(", ")+" read "+s.bits(tick)+" at tick "+tick+".");
}

function layout(intro,shareButton){
  const action=(k,name,svg,style="icon")=>`<button class="${style}" data-move="${k}" aria-label="${name}" title="${name}">${icon(svg,18)}</button>`;
  return intro("Structures","Find a part of the computer, watch its cells change, then open the full circuit.",shareButton)+
  `<section class="structure-lab" aria-label="Structure dictionary">
    ${finder("structure",topics,["Station","Relay","Fixed head","Halt"])}
    <div class="structure-work">
      <section id="structure-list" class="bench structure-list" aria-label="Matching entries">
        <div class="row spread"><h3 id="structure-count" role="status"></h3>
          <button class="minor" id="structure-sort">Sort A–Z</button>
        </div>
        <div id="structure-items"></div>
      </section>
      <article class="bench structure-preview" aria-label="Structure simulator" id="structure-preview">
        <div class="structure-head">
          <div class="row spread"><h2 id="structure-name"></h2>
            <a id="structure-run" class="solid">Open simulator ${icon("arrow",17)}</a></div>
          <p id="structure-meaning"></p>
        </div>
        <div class="structure-vis">
          <div class="structure-tools">
            <div class="structure-key" id="structure-key">
              <span>Watched sites</span><span id="structure-input-key">Inputs one tick back</span><span>Read now</span>
            </div>
            <div class="structure-zoom" role="group" aria-label="Grid zoom">
              <button class="icon" id="structure-minus" aria-label="Zoom out" title="Zoom out" aria-controls="structure-grid">${icon("minus",18)}</button>
              <button id="structure-fit" aria-label="Fit grid" title="Fit grid" aria-controls="structure-grid">100%</button>
              <button class="icon" id="structure-plus" aria-label="Zoom in" title="Zoom in" aria-controls="structure-grid">${icon("plus",18)}</button>
            </div>
          </div>
          <canvas id="structure-grid" role="img" aria-describedby="structure-key"></canvas>
          <div class="structure-read"><span id="structure-probes"></span><b id="structure-bits"></b></div>
        </div>
        <div class="structure-transport">
          ${action("play","Play preview","play","play")}
          ${action("start","First tick","restart")}
          ${action("back","Previous tick","prev")}
          ${action("next","Next tick","next")}
          <input type="range" id="structure-scrub" aria-label="Preview tick">
          <output id="structure-tick" for="structure-scrub"></output>
        </div>
        <div class="structure-foot">
          <p id="structure-watch"></p>
          <div class="row spread">
            <span id="structure-topic"></span>
            <a id="structure-ref" target="_blank" rel="noopener" class="source">Study on GitHub ↗</a>
          </div>
        </div>
      </article>
      <div class="bench structure-none" hidden>
        <h2>No matching entries</h2>
        <p>Try another word, clear the category, or look in circuits and research notes below.</p>
        <button id="structure-clear" class="outline">Show all structures</button>
      </div>
    </div>
    <aside class="structure-more">
      <h2>Elsewhere in the project</h2>
      <p>The search box also looks through all circuit titles and study names. These results span all categories.</p>
      <details id="structure-circuits"><summary></summary><div></div></details>
      <details id="structure-studies"><summary></summary><div></div></details>
    </aside>
  </section>`;
}

const studyName=id=>id.split("_").map(s=>/^(NAND|NOR|XOR|CTS|DFA|FIFO)$/.test(s)?s:s[0]+s.slice(1).toLowerCase()).join(" ");
function references(root,list,label,render){
  const summary=root.querySelector("summary"),out=root.querySelector("div");
  summary.textContent=list.length.toLocaleString("en-US")+" "+label;
  let n=0;
  out.innerHTML="";
  function more(){
    const items=list.slice(n,n+24);
    out.querySelector("button")?.remove();
    out.insertAdjacentHTML("beforeend",items.map(render).join(""));
    n+=items.length;
    if(n<list.length){
      const b=document.createElement("button");
      b.className="outline";b.textContent="Show more";b.onclick=more;
      out.append(b);
    }
  }
  root.ontoggle=()=>{if(root.open&&!n)more();};
  if(root.open)more();
}

export function structureBrowser({main,model,params,share,intro,shareButton}){
  main.innerHTML=layout(intro,shareButton);
  bindList(main,"structure");
  const get=sel=>main.querySelector(sel);
  const field=get("#structure-search"),list=get("#structure-items"),grid=get("#structure-grid"),
    scrub=get("#structure-scrub"),play=get('[data-move="play"]'),preview=get("#structure-preview");
  const circuits=circuitSections(experiments).flatMap(([label,items])=>items.map(([url,name,extra])=>({url,name,label,extra})));
  field.value=params.get("q")??"";
  let topic=Object.hasOwn(topics,params.get("topic"))?params.get("topic"):"";
  let active=byId.get(params.get("term")),alpha=params.get("sort")==="az",sim,frame,tick,raf;
  let zoom=Math.max(0,previewScales.indexOf(Number(params.get("zoom"))));
  const minus=get("#structure-minus"),plus=get("#structure-plus"),fit=get("#structure-fit");
  const hash=()=>{
    const query=new URLSearchParams();
    if(active)query.set("term",active.id);
    if(topic)query.set("topic",topic);
    if(field.value)query.set("q",field.value);
    if(alpha)query.set("sort","az");
    if(frame&&tick!==active.tick)query.set("t",tick);
    if(zoom)query.set("zoom",previewScales[zoom]);
    return "#structures"+(query.size?"?"+query:"");
  };
  const updateUrl=()=>history.replaceState(null,"",hash());
  const draw=()=>{
    if(!frame)return;
    paint(grid,frame,active,tick,previewScales[zoom]);
    minus.disabled=zoom===0;
    plus.disabled=zoom===previewScales.length-1;
    fit.textContent=previewScales[zoom]+"%";
    // Reserve the legend space so starting playback cannot move the grid.
    get("#structure-input-key").style.visibility=tick===frame.first?"hidden":"";
    get("#structure-tick").textContent="Tick "+tick;
    get("#structure-bits").textContent=frame.bits(tick);
    scrub.value=tick;
    scrub.style.setProperty("--pct",100*(tick-frame.first)/(frame.last-frame.first)+"%");
    get('[data-move="back"]').disabled=tick===frame.first;
    get('[data-move="next"]').disabled=tick===frame.last;
  };
  function setZoom(index){
    zoom=Math.min(previewScales.length-1,Math.max(0,index));
    draw();
    updateUrl();
  }
  minus.onclick=()=>setZoom(zoom-1);
  plus.onclick=()=>setZoom(zoom+1);
  fit.onclick=()=>setZoom(0);
  function seek(t){
    tick=Math.max(frame.first,Math.min(frame.last,Math.floor(t)));
    draw();
  }
  function playLabel(playing){
    play.innerHTML=icon(playing?"pause":"play",17);
    play.title=playing?"Pause preview":"Play preview";
    play.setAttribute("aria-label",play.title);
  }
  function pause(){
    cancelAnimationFrame(raf);
    raf=0;
    playLabel(false);
  }
  function move(action){
    const playing=!!raf;
    pause();
    if(action==="play"&&!playing){
      if(tick===frame.last)seek(frame.first);
      const start=performance.now(),initial=tick;
      const delay=Math.max(38,Math.min(600,4500/(frame.last-frame.first)));
      playLabel(true);
      function advance(now){
        const pos=initial+Math.floor((now-start)/delay);
        if(pos>tick)seek(pos);
        if(tick<frame.last)raf=requestAnimationFrame(advance);
        else{pause();updateUrl();}
      }
      raf=requestAnimationFrame(advance);
    }else if(action!=="play")seek(action==="start"?frame.first:tick+(action==="next"?1:-1));
    updateUrl();
  }
  main.querySelectorAll("[data-move]").forEach(b=>b.onclick=()=>move(b.dataset.move));
  scrub.oninput=()=>{pause();seek(Number(scrub.value));updateUrl();};
  function select(term,t){
    pause();
    active=term;
    list.querySelectorAll("[data-term]").forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.term===term?.id)));
    preview.hidden=!term;
    get(".structure-none").hidden=!!term;
    if(!term){frame=null;sim=null;return;}
    if(sim?.scene!==term.scene||(sim.clip&&sim.clip!==term))sim={scene:term.scene,...labRun(term.scene,model,term)};
    frame=sampleStructure(term,sim);
    get("#structure-name").textContent=term.name;
    get("#structure-meaning").textContent=term.meaning;
    get("#structure-topic").textContent=topics[term.topic];
    get("#structure-watch").textContent=term.watch;
    get("#structure-run").href=frame.href;
    get("#structure-ref").href=source(term.file);
    const {sites}=term;
    const range=sites.length>2&&sites.every((x,j)=>x===sites[0]+j);
    get("#structure-probes").textContent=(sites.length===1?"Site ":"Sites ")+
      (range?sites[0]+"…"+sites.at(-1):sites.join(", "))+((frame.width>300)?" · gap omitted":"");
    scrub.min=frame.first;scrub.max=frame.last;
    seek(t??term.tick);
  }
  function updateReferences(){
    const keys=words(field.value);
    const row=({name,url,label})=>`<div><a href="${asText(url)}">${asText(name)} →</a><span>${asText(label)}</span></div>`;
    const matches=circuits.filter(({name,label,extra,url})=>includes(normalize([name,label,extra,url].join(" ")),keys));
    const articles=studies.filter(([name,title])=>includes(normalize(name+" "+title),keys));
    const cite=([file,title,url])=>`<div><a href="${source(file)}" target="_blank" rel="noopener">${asText(studyName(file))} ↗</a><span>${asText(title)}</span>
      ${url?`<a class="study-run" href="${asText(url)}">Run example →</a>`:""}</div>`;
    const a=get("#structure-circuits"),b=get("#structure-studies");
    if(!active&&keys.length){a.open=matches.length>0;b.open=!a.open&&articles.length>0;}
    references(a,matches,"circuit examples",row);
    references(b,articles,"research notes",cite);
  }
  function render(keep=false,t){
    const results=search(field.value,topic);
    if(alpha)results.sort((a,b)=>a.name.localeCompare(b.name,"en"));
    main.querySelectorAll("[data-topic]").forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.topic===topic)));
    get("#structure-count").textContent=results.length+(results.length===1?" entry":" entries");
    get("#structure-sort").textContent=alpha?"Sort by purpose":"Sort A–Z";
    list.innerHTML=results.map(item=>`<button data-term="${item.id}" aria-controls="structure-preview">
      <span>${item.name}</span><small>${topics[item.topic]}</small>${icon("arrow",15)}</button>`).join("");
    select(keep&&results.includes(active)?active:results[0],t);
    const cur=list.querySelector('[aria-pressed="true"]');
    list.scrollTop=cur?cur.offsetTop-list.offsetTop:0;
    updateReferences();
  }
  list.onclick=e=>{
    const b=e.target.closest("[data-term]");
    if(!b)return;
    select(byId.get(b.dataset.term));updateUrl();
    if(innerWidth<750)preview.scrollIntoView({block:"nearest"});
  };
  field.oninput=()=>{render();updateUrl();};
  main.querySelectorAll("[data-topic]").forEach(b=>b.onclick=()=>{
    topic=b.dataset.topic;render();updateUrl();
  });
  get("#structure-sort").onclick=()=>{alpha=!alpha;render(true);updateUrl();};
  function find(q){
    topic="";field.value=q;render();updateUrl();field.focus({preventScroll:true});
  }
  get("#structure-clear").onclick=()=>find("");
  main.querySelectorAll("[data-find]").forEach(b=>b.onclick=()=>find(b.dataset.find));
  get("#share").onclick=()=>{pause();updateUrl();share(hash());};
  const resize=new ResizeObserver(draw);
  resize.observe(grid);
  const requested=params.has("t")?Number(params.get("t")):null;
  render(true,Number.isFinite(requested)?requested:undefined);
  return {dispose(){pause();resize.disconnect();}};
}
