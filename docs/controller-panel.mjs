import {GATES} from "./engine.mjs";

export function panel(s){
  if(s.bank){
    const time=s.mode==="recall"?300:2694;
    return `<div class="row spread"><h3>Sixteen sites <b></b></h3><span></span></div>
      <div class="byte-grid gate-bank">${s.bank.map(({site},k)=>{
        const g=GATES[k];
        return `<button data-gate="${g.hex}" data-pass="${time}" aria-pressed="${k===parseInt(s.word,16)}" title="${g.name} · Site ${site}"><small>${g.hex} · ${g.name}</small><b>·</b><small>Site ${site}</small></button>`;
      }).join("")}</div>
      <small>Watch the cells change until tick ${time}. Each then holds one answer. Choose a gate to run its program at the same inputs.</small>`;
  }
  return `<div class="row spread"><h3>Register transfers</h3><span></span></div>
    <div class="byte-grid clock-grid">${s.samples.map(({t},i)=>
      `<button data-pass="${t+8}" title="Round ${i} · Register at tick ${t+8}"></button>`).join("")}</div>
    <small>One register value every eight ticks. Purple marks a transfer from B. Choose a bit to inspect that tick.</small>`;
}

export function update(panel,s,t){
  const status=panel.querySelector(".row span");
  if(s.bank){
    const time=s.mode==="recall"?300:2694,k=parseInt(s.word,16);
    const done=t>=time;
    panel.querySelector("h3 b").textContent="Q = "+s.cell(t,2);
    status.textContent=!done?"Live at tick "+t:t===s.end?s.first?"First 01 at "+s.end:"Silent forever":
      `Saved at ${time} · ${GATES[k].name} = ${s.bank[k].bit}`;
    panel.querySelectorAll("[data-gate]").forEach((button,i)=>{
      const bit=done?s.bank[i].bit:s.cell(t,s.bank[i].site);
      button.querySelector("b").textContent=bit;
      button.classList.toggle("read",!!bit);
      button.classList.toggle("marked",i===k&&done);
    });
    return;
  }
  let n=0;
  panel.querySelectorAll("[data-pass]").forEach((button,i)=>{
    const {next,send,t:start}=s.samples[i],ready=t>=start+8;
    if(ready&&send)n++;
    button.textContent=ready?next:"·";
    button.classList.toggle("read",ready);
    button.classList.toggle("marked",ready&&send);
    button.setAttribute("aria-current",t>=start&&t<start+8?"step":"false");
    button.setAttribute("aria-label",button.title+(ready?" · "+next+(send?" copied from B":""):""));
  });
  const prefix=s.lamps?(s.lamps.find(x=>x<=t)?(s.west?"West":"East")+" active · ":"Watching both · "):"";
  status.textContent=prefix+n+(n===1?" transfer":" transfers");
}
