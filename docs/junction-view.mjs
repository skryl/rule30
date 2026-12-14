// Each input spans a number of 4,141-tick intervals. The two tracks
// express each distance in its own travel units, not literal sites.
export function meetingPanel(s){
  const {k,n,visits,hit,gate,threshold}=s.meeting;
  const counter=visits.length?`<div class="ct-register j-count">${visits.map(({t},i)=>
    `<button data-pass="${t}" title="Inspect the count at tick ${t}">${i?"Op "+s.meeting.ops[i-1]:"Load"} <b>·</b></button>`).join("")}</div>`:"";
  if(gate)return `<div class="row spread"><h3>Starting count <b></b></h3><span></span></div>
    <div class="ct-register j-tests">${s.events.slice(0,4).map((e,i)=>
    `<button data-pass="${e.tick}">${["Input","Above "+threshold,"XOR","Route"][i]} <b>·</b></button>`).join("")}</div>
    ${counter}<small>The receiver keeps one comparison bit. Choose a command to see the resulting count.</small>`;
  const rail=(length,name)=>`<div class="j-rail"><strong>${name} ${length}</strong><span>${
    Array.from({length:Math.max(k,n,1)},(_,i)=>`<i class="${i<length?"part":""}"></i>`).join("")}</span></div>`;
  return `<div class="row spread"><h3>Distance test <b></b></h3><span></span></div>
    <div class="j-approach">${rail(k,"k")}<button data-pass="${hit}" title="Jump to the first report">Sites<br>−1…7</button>${rail(n,"n")}</div>
    <div class="j-triangle">${Array.from({length:5},(_,i)=>
      `<button data-pass="${hit+i}" aria-label="Inspect tick ${hit+i}"><span>t ${hit+i}</span>${"<i></i>".repeat(9-2*i)}</button>`).join("")}</div>
    ${counter}<small>Each block takes 4,141 ticks. Select a row to follow the nine cells down to the equality bit.${visits.length?" That bit loads the counter below the triangle.":""}</small>`;
}

export function updateMeeting(panel,s,t){
  const {k,n,hit,order,visits,gate,old,threshold}=s.meeting;
  const title=panel.querySelector(".row b"),note=panel.querySelector(".row span");
  const current=visits.findLastIndex(v=>v.t<=t);
  const status=`Count ${visits[current]?.measured}`;
  if(gate){
    const progress=s.index(t);
    title.textContent=progress>=2?s.events[2].value:"…";
    note.textContent=current>=0?status:t>=gate?"Read at site "+gate:"Old count "+old;
    const vals=[old,Number(old>threshold),s.events[2].value,s.events[3].value];
    panel.querySelectorAll(".j-tests button").forEach((el,i)=>{
      el.querySelector("b").textContent=i<=progress?vals[i]:"·";
      el.setAttribute("aria-current",i===progress?"step":"false");
    });
  }else{
    title.textContent=t>=hit?`${k} ${order} ${n}`:"…";
    note.textContent=current>=0?status:t<hit?"Watching · t "+t:t<hit+4?"First report · t "+hit:
      "Equality bit "+s.events[s.index(hit+4)].raw;
    const moved=Math.min(t,hit)/4141;
    panel.querySelectorAll(".j-rail .part").forEach(el=>{
      const i=[...el.parentNode.querySelectorAll(".part")].reverse().indexOf(el);
      el.style.setProperty("--left",100*Math.max(0,Math.min(1,i+1-moved))+"%");
    });
    const index=s.index(hit);
    panel.querySelectorAll(".j-triangle button").forEach((el,i)=>{
      const visible=t>=hit+i;
      el.setAttribute("aria-current",visible&&i===Math.min(t-hit,4)?"step":"false");
      const bits=s.events[index+i].raw;
      el.querySelectorAll("i").forEach((cell,j)=>cell.textContent=visible?bits[j]:"·");
    });
  }
  panel.querySelectorAll(".j-count button").forEach((el,i)=>{
    el.querySelector("b").textContent=i<=current?visits[i].measured:"·";
    el.setAttribute("aria-current",i===current?"step":"false");
  });
}
