import {GATES} from "./engine.mjs";

export function setupFlow(s){
  const {dependent,hits,y,z,formula1,formula2,firstTitle,secondTitle}=s.flow;
  const middle=[hits[0].t+8,"Site 2","Operand V"];
  const start=[y.t,firstTitle,formula1],end=[z.t,secondTitle,formula2];
  return `<div class="row spread"><h3>${dependent?"Two marked reports":"Thirteen transfers"}</h3><span></span></div>
    <div class="byte-grid flow-row">${(dependent?[start,middle,end]:[middle,start,end]).map(([t,title,expr])=>
      `<button data-pass="${t}"><small>${title}</small><b>·</b><i>${expr} · t ${t}</i></button>`).join("")}</div>
    <small data-flow-note></small>`;
}
export function updateFlow(panel,s,t){
  const {dependent,hits,y,z,v,limit,original}=s.flow;
  const values=dependent?[y.bit,v,z.bit]:[v,y.bit,z.bit];
  const n=hits.filter(h=>t>=h.t).length;
  panel.querySelector(".row span").textContent=t>limit?"Reader silent":dependent?`${n} of 2 reports`:`${n} of 13 transfers`;
  const buttons=Array.from(panel.querySelectorAll("[data-pass]"));
  buttons.forEach((b,i)=>{
    const ready=t>=+b.dataset.pass;
    b.querySelector("b").textContent=ready?values[i]:"·";
    b.setAttribute("aria-current",ready&&(!buttons[i+1]||t<+buttons[i+1].dataset.pass)?"step":"false");
    b.classList.toggle("read",ready);
    b.classList.toggle("marked",ready&&i===(dependent?1:0));
  });
  panel.querySelector("[data-flow-note]").textContent=s.flip?
    `Only site 2 changed after tick ${s.edit[0]}. Last result in the ordinary run · ${original.bit} at tick ${original.t}.`:
    dependent?`The next gate uses V from the first report. After tick ${limit} both patterns stay absent.`:
    "Both answers use the same operand V. The reader counts transfers 12 and 13.";
}

export function flowLesson(s){
  const {dependent,g,h,reuse,sum,limit}=s.flow;
  const choose=(id,label,k)=>`<label>${label}<select aria-label="${label}" data-flow="${id}">${GATES.map((entry,j)=>
    `<option value="${entry.hex}" ${j===k?"selected":""}>${entry.hex} · ${entry.name}</option>`).join("")}</select></label>`;
  return `<h2>Build a two-gate program</h2><p>${dependent?
    "G takes A and B. H takes one of those inputs and the result V from G. Change either gate to try all 512 programs.":
    "Both gates take A and V, the bit received from site 8. Pick two gates to try any of 256 output pairs."}</p>
  <div class="flow-choose">
    ${choose("g","Gate G",g)}${choose("h","Gate H",h)}
    ${dependent?`<label>Reuse<select aria-label="Reuse input" data-flow="reuse"><option ${reuse==="A"?"selected":""}>A</option><option ${reuse==="B"?"selected":""}>B</option></select></label>`:""}
  </div>
  <p>${sum?(dependent?"Half adder · G computes the sum by XOR. H returns one when the reused bit is one and the sum is zero. That gives carry.":"Half adder · XOR gives sum, AND gives carry. Both work from the two original bits."):
    dependent?`The clock allows both reports through tick ${limit}. The data choose when they occur.`:
    "The clock updates the same register many times between the first input and the outputs."}</p>
  <div class="revisit-list">${[["Half adder",dependent?"6/2/A":"6/8"],["Two NANDs","7/7"+(dependent?"/B":"")],["NOR then XOR","1/6"+(dependent?"/A":"")]].map(([title,word])=>
    `<button data-opcode="${word}"><span>${title}</span><b>${word}</b><small>Load ↗</small></button>`).join("")}</div>`;
}
