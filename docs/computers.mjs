import {icon} from "./player.mjs";

export const computers=[
  ["simple","Simple computer","4 states","16 Boolean instructions on two bits. Run a program or try an instruction below."],
  ["trits","Two-trit computer","9 states","Program two three-valued registers. Watch real Rule 30 cells perform a move, a test or an addition."],
  ["bobbin","Bobbin","5 phases","A growing queue of bits. Step through the source and test its experimental Rule 30 clock separately."],
  ["eight","Eight-phase computer","8 phases","Edit a tag program and inspect each binary command. Try Track to see the eight rules used by the universal source compiler."],
  ["universal","Universal machine","Source only","Program an unrestricted two-counter machine and inspect its cyclic tag translation. A universal Rule 30 alarm remains open."],
];
export const machine=id=>computers.find(c=>c[0]===id)??computers[0];

export function computerIntro(id,actions){
  const [key,title,power,description]=machine(id);
  const options=computers.map(([code,name,level])=>
    `<option value="${code}" ${key===code?"selected":""}>${name} · ${level}</option>`).join("");
  return `<div class="intro pc-intro">
    <div class="pc-heading">
      <div class="pc-cap"><span class="eyebrow">Choose a computer</span><span class="light">${power}</span></div>
      <div class="pc-pick">
        <h1>${title}</h1>${icon("down",25)}
        <select aria-label="Computer" id="computer">${options}</select>
      </div>
      <p>${description}</p>
    </div>
    <div class="actions">${actions}</div>
  </div>`;
}
