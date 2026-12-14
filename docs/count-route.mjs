// These bars show the two schedules. Only the selected path supplies cells.
export function routePanel(s){
  const {depth,long,sync,join,registers,stop}=s.route;
  const short=depth-50*long;
  const lines=["Short","Long"].map((name,i)=>
    `<button data-route="${i}" aria-pressed="${long===i}">
      <span>${name} <small>${short+50*i}</small></span>
      <span class="ct-bar" style="grid-template-columns:${i?"1fr":(sync-432)+"fr 216fr 216fr"}">
        <span>Count</span>${i?"":"<i>Swap</i><i>Swap</i>"}<b></b>
      </span>
    </button>`).join("");
  return `<div class="row spread"><h3>Same program <b></b></h3><span data-progress></span></div>
    <div class="ct-tracks"><div>${lines}</div>
      <button data-pass="${sync}">Meet <strong>t ${sync}</strong><small>Site ${join}</small></button>
    </div>
    <div class="ct-register">${registers.filter(e=>e.i>=0).map(({i,t})=>
      `<button data-pass="${t}" title="${i?"After packet "+i:"Common start"} at tick ${t}">·</button>`).join("")}
      <button data-pass="${stop}">Pulse <b>·</b></button></div>
    <small>Switch routes to keep the current tick. Select a register reading or the pulse test to inspect its cells.</small>`;
}

export function updateRoute(panel,s,t){
  const {depth,sync,steps,registers,stop,hits}=s.route;
  const cells=registers.filter(e=>e.i>=0);
  const k=cells.findLastIndex(e=>e.t<=t);
  const live=k<0?"":cells[k].state;
  panel.querySelector(".row b").textContent=t>=stop?hits.length?"Accept":"Reject":
    k<0?"":"Trit "+live;
  panel.querySelector("[data-progress]").textContent=t<60*steps?
    (depth-7*Math.floor(t/60))+" blocks at last check":t<sync?"Meet in "+(sync-t)+" ticks":
    t<stop?k+" of "+(cells.length-1)+" commands":"Pulses seen "+hits.filter(x=>x<=t).length;
  panel.querySelector(".ct-tracks").style.setProperty("--cursor",Math.min(100,t/sync*100)+"%");
  panel.querySelectorAll(".ct-register button").forEach((el,i)=>{
    el.setAttribute("aria-current",i===(t>=stop?cells.length:k)?"step":"false");
    if(i===cells.length)el.querySelector("b").textContent=t<stop?"·":hits.length?"1":"0";
    else el.textContent=i<=k?cells[i].state:"·";
  });
}

export function subtractPanel(s){
  return `<div class="row spread"><h3>Binary result <b></b></h3><span></span></div>
    <div class="ct-register">${s.digits.slice().reverse().map(({old,t})=>
      `<button data-pass="${t}" title="Digit written at tick ${t}">${old} → <b>·</b></button>`).join("")}</div>
    <small>The rightmost digit is written first. Select any digit to see when it changes. The readout collects writes from different ticks.</small>`;
}

export function updateSubtract(panel,s,t){
  const k=s.digits.findLastIndex(e=>e.t<=t);
  const shown=k<0?"":s.digits[k].result;
  panel.querySelector("h3 b").textContent=shown.padStart(s.digits.length,"·");
  const i=Math.min(Math.floor(t/288),s.digits.length-1);
  panel.querySelector(".row span").textContent=t===s.end?"Final borrow "+s.carry:"Incoming borrow "+s.digits[i].carry;
  panel.querySelectorAll(".ct-register button").forEach((el,j)=>{
    const d=s.digits.length-1-j;
    el.setAttribute("aria-current",i===d?"step":"false");
    el.querySelector("b").textContent=d<=k?s.digits[d].high:"·";
  });
}
