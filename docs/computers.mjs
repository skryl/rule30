import {icon} from "./player.mjs";

export const computers=[
  ["simple","Simple computer · 2 bits","4 states","Run 16 Boolean instructions on two bits. Each instruction is part of the initial Rule 30 row."],
  ["trits","Ternary computer · 2 trits","9 states","A trit is a digit that can be 0, 1 or 2. Program two trits. Watch Rule 30 cells perform a move, a test or an addition."],
  ["bobbin","Cyclic tag system · 5 rules","Fixed program","Remove the first bit of the queue. On a 1, append the current rule’s word. On a 0, append nothing. Advance to the next rule either way."],
  ["eight","Cyclic tag system · 8 rules","Programmable","Each step reads and removes a bit. Only a 1 adds the current rule’s word to the queue. Cycle through eight rules, edit a rule or try the repeating halt signal."],
  ["universal","Two-counter computer","Unbounded counters","Program a Minsky machine with two counters. Inspect each Rule 30 read and see how a cyclic tag system can carry out the same instruction."],
];

const approach={simple:"simulation",trits:"counters",bobbin:"tags",eight:"tags",universal:"counters"};
const power={
  simple:["REG · finite state · O(1) space","Four register states. A pass over n instructions takes O(n) time. A final-state test recognizes a regular language (REG)."],
  trits:["REG · finite state · O(1) space","Nine register states. A pass over n instructions takes O(n) time. A final-state test recognizes a regular language (REG)."],
  bobbin:["Finite circuits · halting in RE","This fixed table can evaluate any finite NAND circuit. Its exact power is open. General halting is recursively enumerable (RE). Whether it is decidable remains open."],
  eight:["Source halting · RE-complete","A fixed eight-rule cyclic tag system can simulate any two-counter machine. Its halting problem is complete for the recursively enumerable languages (RE). This classification applies to the source model. Individual examples can be simpler."],
  universal:["Universal source · halting is RE-complete","Two unbounded counters suffice for arbitrary computation. The halting problem is recursively enumerable (Σ₁⁰-complete) and undecidable."]
};
export const machine=id=>computers.find(c=>c[0]===id)??computers[0];

export function computerIntro(id,actions){
  const [key,title,level,description]=machine(id);
  const [classification,detail]=power[key];
  const options=computers.map(([code,name])=>
    `<option value="${code}" ${key===code?"selected":""}>${name}</option>`).join("");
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
        <p>${detail} <span id="pc-observation">${assisted?"An external reader tracks the command trace. The separate width test relies on an external check of a proposed computation history. Universality of Rule 30 remains open.":"These bounds concern the register machine. Drawing the spacetime grid takes additional resources."}</span> <a href="#proof?route=${approach[key]}">Results and open questions →</a></p>
      </details>
      <p>${description}</p>
      <div class="actions">${actions}</div>
    </div>
  </div>`;
}
