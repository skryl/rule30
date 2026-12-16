import {icon} from "./player.mjs";

export const computers=[
  ["simple","Simple computer","4 states","Run 16 Boolean instructions on two bits. Each instruction is part of the initial Rule 30 row."],
  ["trits","Two-trit computer","9 states","Program two three-valued registers. Watch Rule 30 cells perform a move, a test or an addition."],
  ["bobbin","Bobbin","5 phases","Run the original five rules. A moving reader follows the queue, and a separate receiver tests for a halt."],
  ["eight","Eight-phase computer","8 phases","Run Track, test the repeating halt signal or edit the tag rules. Inspect the head and writes on a Rule 30 row."],
  ["universal","Universal machine","2 counters","Edit a counter program, inspect its Rule 30 reads and compare the two-sweep tag translation."],
];

const power={
  simple:["REG · finite state · O(1) space","Four register states. A pass over n instructions takes O(n) time. A final-state test recognizes a regular language (REG)."],
  trits:["REG · finite state · O(1) space","Nine register states. A pass over n instructions takes O(n) time. A final-state test recognizes a regular language (REG)."],
  bobbin:["Finite circuits · halting in RE","This fixed table can evaluate any finite NAND circuit. Its exact power is open. General halting is recursively enumerable (RE). Whether it is decidable remains open."],
  eight:["Universal source · halting is RE-complete","A fixed Track table can simulate every two-counter program. This classification applies to the source model. Individual presets can be simpler."],
  universal:["Universal source · halting is RE-complete","Two unbounded counters suffice for arbitrary computation. The halting problem is recursively enumerable (Σ₁⁰-complete) and undecidable."]
};
export const machine=id=>computers.find(c=>c[0]===id)??computers[0];

export function computerIntro(id,actions){
  const [key,title,level,description]=machine(id);
  const [classification,detail]=power[key];
  const options=computers.map(([code,name,cap])=>
    `<option value="${code}" ${key===code?"selected":""}>${name} · ${cap}</option>`).join("");
  const assisted=["bobbin","eight","universal"].includes(key);
  return `<div class="intro pc-intro">
    <div class="pc-heading">
      <div class="pc-cap"><label for="computer" class="eyebrow">Switch machine</label><span>5 simulators</span></div>
      <div class="pc-pick">
        <h1>${title}</h1>${icon("down",28)}
        <select aria-label="Computer" id="computer">${options}</select>
      </div>
      <div class="pc-level"><span>${level}</span><span>${assisted?"External reader":"Direct Rule 30"}</span></div>
    </div>
    <div class="pc-info">
      <details class="pc-class"><summary>${classification}</summary>
        <p>${detail} ${assisted?"The browser supplies memory and control to the moving reader. Universality of unaided Rule 30 remains open.":"These bounds concern the register machine. Drawing the spacetime grid takes additional resources."} <a href="#proof?lab=alarm">Research update →</a></p>
      </details>
      <p>${description}</p>
      <div class="actions">${actions}</div>
    </div>
  </div>`;
}
