// The observer follows a cursor when the guard to its east is high.
// No choice in the observer affects any Rule 30 cell.
const layouts=new Map([
  [4,{first:12,target:27,patch:"11001111"}],
  [8,{first:20,target:61,patch:"11101110011111010110110000"}]
]);

export function joinRun(count=8,prepared=true){
  if(!layouts.has(count)||typeof prepared!=="boolean")throw new RangeError("Choose four or eight starts and a patch setting");
  const {first,target,patch}=layouts.get(count);
  const last=target+12;
  // Include both sides of the entire backward light cone. The i-th
  // patch bit starts at -8-i. The 32-bit seed begins at site 0.
  const origin=last+patch.length+9,span=2*origin+32;
  let row=new Uint8Array(span);
  for(let j=0;j<32;j++)row[origin+j]=(0xde2d3d3b>>>j)&1;
  if(prepared)for(let j=0;j<patch.length;j++)row[origin-8-j]=Number(patch[j]);
  const paths=Array.from({length:count},()=>[]);
  const frames=[];
  let joined=null,shared=null;
  for(let t=0;t<=last;t++){
    const next=new Uint8Array(span);
    for(let i=1;i+1<span;i++)next[i]=row[i-1]^(row[i]|row[i+1]);
    if(t>=first){
      const current=[];
      for(let i=0;i<count&&first+i<=t;i++){
        const start=first+i,prev=paths[i].at(-1);
        const site=prev?prev.site+prev.guard:start-7;
        const k=origin+site;
        const step={
          t,start,site,target:row[k-1],source:row[k],guard:row[k+1],
          next:next[k+row[k+1]],gates:prev?prev.gates+1-prev.guard:0
        };
        paths[i].push(step);
        current.push(step);
      }
      const places=new Set(current.map(p=>p.site)).size;
      if(places===1&&current.length===count){
        if(joined===null)joined=t;
        if(shared===null&&!current[0].guard)shared=t+1;
      }
      frames.push({t,places,current});
    }
    row=next;
  }
  return {first,last,target,paths,joined,shared,frames,patch:prepared?patch:"0".repeat(patch.length)};
}

const notes="https://github.com/skryl/rule30/blob/main/research/coupler/stripe_select/BANK_VOTE_FLOW_MERGE.md";
const initial={count:8,prepared:true,t:61,track:0};
const option=(group,value,label,pressed)=>'<button type="button" data-join-'+group+'="'+value+'" aria-pressed="'+pressed+'">'+label+'</button>';
const step=(by,off)=>'<button type="button" data-join-step="'+by+'"'+(off?" disabled":"")+'>'+(by>0?"Next":"Back")+'</button>';

function chart(run,t,track){
  const {paths,frames,first,last,joined}=run;
  const min=first-8,max=Math.max(...paths.map(p=>p.at(-1).site))+1;
  const x=u=>+(40+360*(u-first)/(last-first)).toFixed(2);
  const y=i=>+(193-172*(i-min)/(max-min)).toFixed(2);
  const xy=p=>x(p.t)+" "+y(p.site);
  const line=(points,stroke,width)=>points.length?
    '<path d="M'+points.map(xy).join(" L")+'" stroke="'+stroke+'" stroke-width="'+width+'" fill="none"/>':"";
  const label=(x,y,value,anchor="middle",fill="#9eafbf")=>'<text x="'+x+'" y="'+y+'" fill="'+fill+'" text-anchor="'+anchor+'">'+value+'</text>';
  let grid="";
  for(let k=0;k<=4;k++){
    const tick=first+Math.round((last-first)*k/4),site=min+Math.round((max-min)*k/4);
    grid+='<path stroke="#253844" d="M'+x(tick)+' 21V193M40 '+y(site)+'H400"/>';
    grid+=label(x(tick),213,tick)+label(30,y(site)+4,site,"end");
  }
  const draw=(path,active)=>line(path.filter(p=>joined===null||p.t<=joined),active?"#ffbd71":"#82a6c4",active?3.1:1.75);
  const sep=paths.map(p=>draw(p,false)).join("")+draw(paths[track],true);
  const joint=joined===null?"":line(paths[0].filter(p=>p.t>=joined),"#55d2b9",3.4);
  const points=frames[t-first].current;
  const dots=points.map(p=>'<circle cx="'+x(t)+'" cy="'+y(p.site)+'" r="3" fill="#cfe0ea"/>').join("");
  const startDots=paths.map(([p],i)=>'<circle cx="'+x(p.t)+'" cy="'+y(p.site)+'" r="2.5" fill="'+(i===track?"#ffbd71":"#b1d0ec")+'" stroke="#0c141b" stroke-width=".9"/>').join("");
  const pin=points[track];
  return '<svg class="join-chart" viewBox="0 0 424 234" data-join-map role="img" aria-label="Physical site against tick for '+paths.length+' launches. '+(joined===null?"The paths remain separate within the display.":"Every path meets at tick "+joined+".")+'">'+
    grid+label(40,13,"Site ↑","start")+label(400,231,"Tick →","end")+
    '<g stroke-linecap="round" stroke-linejoin="round">'+sep+joint+startDots+'</g>'+
    '<path d="M'+x(t)+' 20V194" stroke="#ffdc9b" stroke-dasharray="3 4"/>'+dots+
    '<circle cx="'+x(t)+'" cy="'+y(pin.site)+'" r="5.5" fill="#0c141b" stroke="#ffbd71" stroke-width="2.5"/>'+
    '</svg>';
}

function readout(run,t,track){
  const {places,current}=run.frames[t-run.first];
  const p=current[track],many=places===1?"position":"positions";
  const choices=current.map((s,i)=>'<option value="'+i+'"'+(i===track?' selected':'')+'>Tick '+s.start+' · Site '+s.site+'</option>').join("");
  const bit=(v,name)=>'<div><small>'+name+'</small><span class="bank-cell'+(v?" high":"")+'">'+v+'</span></div>';
  return '<div class="lab-key"><span class="join-count">'+places+' '+many+'</span><b>'+current.length+' of '+run.paths.length+' started</b></div>'+
    chart(run,t,track)+
    '<div class="lab-key join-key"><b>Selected</b><b>Other paths</b><b>Together</b></div>'+
    '<label class="fan-choose">Follow a start <select data-join-track>'+choices+'</select></label>'+
    '<div class="join-gate">'+bit(p.target,"Target")+bit(p.source,"Source")+bit(p.guard,"Guard")+
    '<b>→</b>'+bit(p.next,"Next bit")+'</div>'+
    '<p class="bank-note join-note">Site '+p.site+' · '+p.gates+' transfers completed. '+
    (p.guard?'Both inputs flip. Follow the source east to site '+(p.site+1)+'.':'Stay at site '+p.site+'. The new source is '+p.target+' XOR '+p.source+' = '+p.next+'.')+'</p>';
}

export function joinExample(state=initial){
  const {count,prepared,t,track}=state;
  const run=joinRun(count,prepared),{first,last,joined,shared,target}=run;
  const outcome=joined===null?"At least two paths are still separate at tick "+last+". The display stops there.":
    "All paths meet at tick <strong>"+joined+"</strong>. They finish a transfer together at tick <strong>"+shared+"</strong> and share every later gate.";
  const times=[[first,"First"],[first+count-1,"All started"],[target,"Tick "+target],[last,"Last"]];
  return '<div class="lab-copy"><p><strong>Can gate chains starting at different times meet?</strong> At ticks '+first+' to '+(first+count-1)+', start one cursor per tick at site t − 7. Each dot marks a start. Compare the paths with and without the prepared bits.</p>'+
    '<div class="lab-choices bank-choices">'+[4,8].map(n=>option("size",n,n+" starts",n===count)).join("")+'</div>'+
    '<div class="fan-seed join-seed"><div class="lab-key">Initial patch <span>Sites −8 to −'+(7+run.patch.length)+'</span></div>'+
    '<code>'+run.patch+'</code><div class="lab-choices">'+option("seed",1,"Prepared",prepared)+option("seed",0,"All zeros",!prepared)+'</div><small>Both rows start with 0xde2d3d3b at sites 0 to 31, low bit first. All other sites are zero.</small></div>'+
    '<p class="join-outcome">'+outcome+'</p>'+
    '<p>A high guard moves the cursor east. A low guard keeps it in place while the target and source combine by XOR. The cursors only observe. Rule 30 computes every bit.</p>'+
    '<p>Lean proves that a finite patch can join any chosen finite interval of starts. The required patch can grow with the interval.</p>'+
    '<div class="lab-links"><a href="'+notes+'">Proof and replay →</a></div></div>'+
    '<div class="lab-graphic join-graphic"><div class="join-data">'+readout(run,t,track)+'</div>'+
    '<div class="strike-step bank-step">'+step(-1,t===first)+'<strong class="join-tick">Tick '+t+' → '+(t+1)+'</strong>'+step(1,t===last)+'</div>'+
    '<input data-join-time type="range" style="--pct:'+100*(t-first)/(last-first)+'%" aria-label="Inspect tick" min="'+first+'" max="'+last+'" value="'+t+'">'+
    '<div class="lab-choices bank-jumps">'+times.map(([v,s])=>option("jump",v,s,v===t)).join("")+'</div></div>';
}

export function attachJoin(panel){
  const state={...initial};
  let run=joinRun();
  function inspect(t){
    state.t=Math.max(run.first,Math.min(t,run.last));
    state.track=Math.min(state.track,state.t-run.first);
    panel.querySelector(".join-data").innerHTML=readout(run,state.t,state.track);
    panel.querySelector(".join-tick").textContent="Tick "+state.t+" → "+(state.t+1);
    const slider=panel.querySelector("[data-join-time]");
    slider.value=state.t;
    slider.style.setProperty("--pct",100*(state.t-run.first)/(run.last-run.first)+"%");
    for(const b of panel.querySelectorAll("[data-join-step]")){
      b.disabled=state.t===(b.dataset.joinStep==="1"?run.last:run.first);
    }
    for(const b of panel.querySelectorAll("[data-join-jump]")){
      b.setAttribute("aria-pressed",Number(b.dataset.joinJump)===state.t);
    }
  }
  panel.onclick=e=>{
    const map=e.target.closest("[data-join-map]");
    if(map){
      const renderer=map.getScreenCTM();
      if(!renderer)return;
      const px=new DOMPoint(e.clientX,e.clientY).matrixTransform(renderer.inverse()).x;
      inspect(Math.round(run.first+(px-40)/360*(run.last-run.first)));
      return;
    }
    const b=e.target.closest("button");
    if(!b)return;
    const d=b.dataset;
    if(d.joinSize||d.joinSeed){
      const size=!!d.joinSize;
      if(size)state.count=+d.joinSize;
      else state.prepared=!!Number(d.joinSeed);
      run=joinRun(state.count,state.prepared);
      if(size){state.t=run.target;state.track=0;}
      panel.innerHTML=joinExample(state);
      panel.querySelector("[data-join-"+(size?"size":"seed")+'][aria-pressed="true"]').focus({preventScroll:true});
    }else if(d.joinStep){
      inspect(state.t+Number(d.joinStep));
      if(b.disabled)panel.querySelector("[data-join-step]:enabled").focus({preventScroll:true});
    }else if(d.joinJump)inspect(+d.joinJump);
  };
  panel.oninput=e=>{if(e.target.matches("[data-join-time]"))inspect(+e.target.value);};
  panel.onchange=e=>{
    if(e.target.matches("[data-join-track]")){
      state.track=+e.target.value;
      inspect(state.t);
      panel.querySelector("[data-join-track]").focus({preventScroll:true});
    }
  };
}
