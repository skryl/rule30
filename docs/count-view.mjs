// Raw blocks from the latest complete pass, followed by the first mismatch.
export function countPanel(s){
  const n=1+Math.max(...s.counts.map(e=>e.d));
  return `<div class="row spread"><h3>Block count <b></b></h3><span></span></div>
    <div class="count-grid">${Array.from({length:n},(_,i)=>
      `<span><small>${1+i*7} – ${7+i*7}</small><b></b></span>`).join("")}</div>
    <small data-count-note></small>`;
}

export function updateCount(panel,s,t){
  const e=s.counts[Math.min(t>>2,s.counts.length-1)];
  const released=t>s.counts.at(-1).t;
  panel.querySelector("h3 b").textContent=e.d;
  panel.querySelector(".row span").textContent=(released?"Released":"Last pass")+" · t "+e.t;
  panel.querySelectorAll(".count-grid span").forEach((item,i)=>{
    item.classList.toggle("unit",i<e.d);
    item.classList.toggle("payload-block",i===e.d);
    item.querySelector("b").textContent=i<=e.d?s.read(e.t,1+i*7,7):"·······";
  });
  panel.querySelector("[data-count-note]").textContent=released?
    `The last count was ${e.d}. Site 2 now holds ${s.cell(t,2)}. Sites 0 and 1 read ${s.read(t,0,2)}.`:
    e.stop?"The payload requests a debit at zero. The detector reads 01.":
    `Green blocks each count once. The payload starts at ${e.x}. Its ${e.p} ${e.p?"requests subtraction.":"preserves every unit."}`;
}
