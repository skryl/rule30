// A finite suffix of the genuine Rule 30 row at a scheduled width.
// Two eight-rule tables with 16 header bits. On both, tau_6 = -44.
// tests/site/site_snapshot.mjs recalculates this from the raw header.
const presets=[
  {label:"Append 0, then empty",table:"01010101",history:"10",input:1},
  {label:"Delete 0 immediately",table:"01010101",history:"0",input:0},
  {label:"Copy 1 forever",table:"11111111",history:"0",input:1}
];
const P=2**20, R=17, k=6, distance=44, block=distance-3, skip=R+3;
const shots=new Map();
const fmt=n=>n.toLocaleString("en-US");

// In coordinates moving east, G(x)[j]=x[j] xor (x[j+1] or x[j+2]).
// Low bits are west. The two unsigned words span the entire visible
// suffix. The only boundary read is to the right, where everything is 0.
export function evolve(state,ticks){
  let lo=Number(state&0xffffffffn)>>>0,hi=Number(state>>32n)>>>0;
  for(let t=0;t<ticks;t++){
    lo^=(lo>>>1)|(hi<<31)|(lo>>>2)|(hi<<30);
    hi^=(hi>>>1)|(hi>>>2);
  }
  return BigInt(lo>>>0)+(BigInt(hi>>>0)<<32n);
}

function headerOf(table){
  return "1"+Array.from(table,b=>b+"1").join("")+"1";
}

function presentation(word){
  return [...word].reverse().join("");
}

// At the chosen widths the label is 0^a 1 h. Use the first such a
// that can afford the block. Keep the very large width in exact form.
export function trial(which){
  const {table,history}=presets[which];
  const output=[...history].map((b,i)=>b==="1"?table[i%8]:"").join("");
  if(!history.endsWith(output))throw Error("Invalid proposed suffix");
  const required=history.slice(0,history.length-output.length);
  if(required.length!==1)throw Error("Unexpected candidate length");
  const rank=4+2*Number(required);
  let label="1"+history,e,exponent,budget;
  for(;;){
    const mark=BigInt("0b1"+presentation(label));
    e=16n*BigInt(P+1)*8n**BigInt(label.length)*mark;
    exponent=16n*(e+1n);
    // floor(log2(P(3*2^exponent - 1 - rank))) = exponent+21.
    budget=(exponent+21n).toString(2).length-1;
    if(budget>=block)break;
    label="0"+label;
  }
  return {table,header:headerOf(table),history,output,required,label,e,rank,exponent,budget};
}

// A full strobe of 2^6 clock periods agrees strictly east of tau_6.
// N=m=1, so the seed extension of 16*8 strobes vanishes mod 64.
// Rightmost differences are invariant under G, including one tick
// before the sample. The display can therefore replay adjacent ticks too.
export function photograph(which,input,delta=0){
  if(![0,1].includes(input)||![-1,0,1].includes(delta))throw Error("Unknown trial");
  const test=trial(which);
  const residue=(4+2*input-test.rank+2**k)%2**k;
  const key=test.header+":"+residue;
  if(!shots.has(key)){
    const start=BigInt("0b"+presentation(test.header))<<BigInt(distance-1);
    shots.set(key,evolve(start,P*residue));
  }
  const state=evolve(shots.get(key),1+delta);
  const bits=presentation(state.toString(2).padStart(block+skip,"0"));
  const observed=bits.slice(0,block);
  const ones=[...observed].filter(b=>b==="1").length;
  const accepted=delta===0&&ones===0;
  const minus=2*P*(1+test.rank)-skip-2*delta;
  return {...test,input,delta,bits,observed,block,skip,residue,ones,accepted,minus};
}

export function markup(){
  return `<section class="card cr-demo" id="current-row" aria-labelledby="cr-title">
    <div class="cr-head">
      <div><span class="eyebrow">External reader · 8 rules</span><h2 id="cr-title">Read the current row</h2></div>
      <a class="source" href="#proof?route=tags">Reader limitations →</a>
    </div>
    <p>An external reader uses the width of the row to propose a history and verify the queue operations. It then checks one block of cells against that candidate. Change the input to see the same test on a different computation.</p>
    <div class="cr-controls">
      <label>Sample test<select id="cr-test">${presets.map((v,i)=>`<option value="${i}">${v.label}</option>`).join("")}</select></label>
      <div><span>Initial queue</span><div class="bb-options" role="group" aria-label="Initial queue">${[0,1].map(i=>`<button type="button" data-cr-input="${i}">${i}</button>`).join("")}</div></div>
      <div><span>Row to display</span><div class="bb-options" role="group" aria-label="Row to display">${["1 tick earlier","Test tick","1 tick later"].map((s,i)=>`<button type="button" data-cr-delta="${i-1}">${s}</button>`).join("")}</div></div>
    </div>
    <div class="cr-body">
      <div class="cr-source"><div><small>Append on 1 · phases 0 to 7</small><b id="cr-rules"></b></div><div><small>Source queue</small><b id="cr-queue"></b></div><div><small>Proposed deletions</small><b id="cr-history"></b></div></div>
      <div class="cr-guides"><span>41 cells in the test</span><span>20 skipped</span></div>
      <div id="cr-bits" role="img"></div>
      <div class="cr-ticks"><span>← Toward the left edge</span><span>Rightmost 1</span></div>
      <div class="cr-result" role="status"><strong id="cr-verdict"></strong><span id="cr-reason"></span></div>
    </div>
    <details><summary>How can this show a row that wide?</summary>
      <p id="cr-width"></p><p id="cr-method"></p>
      <p>For a given table the initial queue selects a starting phase of a common Rule 30 evolution. A distant 1 sets the width. The calculation that checks the proposed queue history takes place outside Rule 30. The browser computes the physical cells from the initial header. It uses the proved period of the displayed part of the row to skip whole cycles. The queue trace is a separate reference. A single failed test never proves that a program runs forever.</p>
      <div class="bb-links"><a class="source" href="#proof?route=tags">Why it works →</a>
      <a class="source" href="https://github.com/skryl/rule30/blob/849dfdbb7bb7736463ba246d81a07ccc539c511d/Rule30/TrackPairReadSnapshotTheorem.lean#L43">Lean proof of the interval →</a></div>
    </details>
  </section>`;
}

export function mount(root){
  const el=id=>root.querySelector("#cr-"+id),host=root.querySelector(".cr-demo");
  let which=0,input=1,delta=0;
  function render(){
    const d=photograph(which,input,delta);
    for(const b of host.querySelectorAll("[data-cr-input]"))b.setAttribute("aria-pressed",String(+b.dataset.crInput===input));
    for(const b of host.querySelectorAll("[data-cr-delta]"))b.setAttribute("aria-pressed",String(+b.dataset.crDelta===delta));
    el("rules").textContent=d.table.split("").join(" ");
    el("history").textContent=d.history.split("").join(" → ");
    el("queue").textContent=input===0?"0 → empty":d.table[0]==="0"?"1 → 0 → empty":"1 → 1 → 1 → …";
    el("bits").innerHTML=Array.from(d.bits,(b,i)=>`<i class="${i<d.block?"probe":"edge"} v${b}" title="${d.bits.length-i-1} cells from right · ${b}">${b}</i>`).join("");
    el("bits").setAttribute("aria-label",`Rule 30 row. Test block ${d.observed}. Right end ${d.bits.slice(d.block)}.`);
    host.dataset.status=delta?"idle":d.accepted?"yes":"no";
    el("verdict").textContent=delta?"No test scheduled":d.accepted?"Halt certified":"No match";
    el("reason").textContent=delta?"The width skips this row. The reader checks no cells.":d.accepted?"All 41 cells are zero. The proposed deletions certify an empty queue.":`${d.ones} of the 41 cells ${d.ones===1?"is":"are"} high. This proposal fails. Keep watching.`;
    el("width").innerHTML=`The exact trimmed width is <b>6 × 2<sup>${fmt(d.exponent+20n)}</sup> − ${fmt(d.minus)}</b> cells. The width selects the label <code>${d.label}</code> at the test tick. Its budget is ${d.budget} cells.`;
    el("method").textContent=`The proposed deletions write ${d.output||"nothing"}, leaving ${d.required} as the only possible initial queue. The header is ${d.header}. Its final 61 cells repeat every ${fmt(64*P)} ticks in coordinates moving right. This view evolves ${fmt(P*d.residue+1+delta)} local steps from the header.`;
  }
  function click(e){
    const b=e.target.closest("button")?.dataset;
    if(b?.crInput!=null)input=+b.crInput;
    else if(b?.crDelta!=null)delta=+b.crDelta;
    else return;
    render();
  }
  function change(){
    which=+el("test").value;
    input=presets[which].input;
    delta=0;
    render();
  }
  el("test").addEventListener("change",change);
  host.addEventListener("click",click);
  render();
  return ()=>{host.removeEventListener("click",click);el("test")?.removeEventListener("change",change);};
}
