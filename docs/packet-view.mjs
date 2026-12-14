import {A, B, packet, compileTrit, maxOps} from "./packet-engine.mjs";
import {$, $$, icon, Player, stage, controls, reduceMotion} from "./player.mjs";
import {proof, packetRevision} from "./research.mjs";

const machines = {
  cycle: ["Three-state counter", Array(6).fill("inc"), 170,
    "Each inc adds one modulo three. Start at 0 and watch every third command return to 0."],
  trit: ["Trit register", ["swap12","merge","swap01","swap12","swap01"], 251,
    "A trit stores 0, 1 or 2. Two swaps and a merge can express all 27 functions of one trit."],
  bit: ["Bit register", ["set","hold","flip","flip","clear"], 107,
    "These four commands cover every possible function of one bit."],
  nand: ["NAND fold", ["1","1","0","1","0","1"], 41,
    "Each packet supplies one input to NAND. The running result supplies the other."],
};
const meaning = {
  0: "NAND with 0 always gives 1.", 1: "NAND with 1 flips the bit.",
  hold: "Keep the bit unchanged.", flip: "Exchange 0 and 1.",
  set: "Write 1 for either input.", clear: "Write 0 for either input.",
  inc: "Add one and wrap 2 back to 0.", up: "Send 1 to 2 and both other states to 1.",
  down: "Send 1 to 0 and both other states to 1.",
  swap01: "Exchange 0 and 1. Keep 2.", swap12: "Exchange 1 and 2. Keep 0.",
  merge: "Send 0 and 2 to 1. Send 1 to 2.",
};
const split = text => text.trim().split(/[\s,]+/).filter(Boolean);
const select = (id, label, options) => `<label class="preset"><span>${label}</span>
  <select id="${id}" aria-label="${label}">${options}</select>${icon("down",14)}</label>`;
const options = items => items.map(([value,label]) => `<option value="${value}">${label}</option>`).join("");

function layout() {
  return `<section class="bench packet" aria-label="Packet simulator">
    <div class="bar">
      ${select("packet-machine","Machine",options(Object.entries(machines).map(([k,[name]]) => [k,name])))}
      ${select("packet-start","Start","")}
      <span class="metadata" id="packet-clock"></span>
      <button class="outline" id="packet-count">${icon("restart",16)} Count mod 3</button>
    </div>
    <div class="workspace">${stage("Packet","Reader")}
      <aside class="monitor">
        <div class="packet-sample">
          <div class="row spread"><h3>Last read</h3><span id="packet-time" class="minor"></span></div>
          <div id="packet-state"></div><div class="minor" id="packet-site"></div>
          <code id="packet-bits"></code>
        </div>
        <div class="packet-lesson">
          <h3 id="packet-step"></h3>
          <div class="row"><code id="packet-op"></code><span class="formula" id="packet-rule"></span></div>
          <div class="packet-meter"><i></i></div>
          <p id="packet-hint"></p>
        </div>
      </aside>
    </div>${controls("instruction")}
    <div class="packet-trace">
      <h3>Jump to a read</h3>
      <div id="packet-reads"></div>
    </div>
  </section>
  <p class="q-caption">Purple marks the incoming packet’s path. Follow the green guide to each read, where the full state lights up.</p>
  <div class="columns packet-lab">
    <section class="card">
      <h2>Write a program</h2><p id="packet-intro"></p>
      <p>Pick a command to append it. Each column shows its result for one starting state.</p>
      <div id="packet-table"></div>
      <form id="packet-editor">
        <div class="row spread"><label for="packet-ops">Commands in execution order</label>
          <button type="button" class="plain" id="packet-clear">Clear</button></div>
        <textarea id="packet-ops" rows="2" autocomplete="off" spellcheck="false" maxlength="256" aria-describedby="packet-help"></textarea>
        <p id="packet-error" role="alert"></p>
        <div class="row spread"><span id="packet-help" class="muted">Up to ${maxOps}, separated by spaces.</span>
          <button class="solid" type="submit">${icon("play",15)} Run program</button></div>
      </form>
    </section>
    <section class="card">
      <h2>Compile a trit function</h2>
      <p>Choose an output for each input. Three choices on each of three rows give 27 functions. Every one takes at most five commands.</p>
      <div class="packet-matrix">
        <div class="light">Input</div><div class="light">Choose output</div>
        ${[0,1,2].map(i => `<span>${i} ${icon("arrow",15)}</span>${[0,1,2].map(j =>
          `<button data-input="${i}" data-output="${j}" aria-label="Map ${i} to ${j}">${j}</button>`).join("")}`).join("")}
      </div>
      <div class="packet-compiled" role="status"><h3 id="packet-length"></h3><code id="packet-shortest"></code></div>
      <button class="solid" id="packet-compile">${icon("play",15)} Run on trit register</button>
    </section>
  </div>
  <section class="card deep packet-notes"><h2>Inside a packet</h2>
    <details><summary>How does the program fit on one row?</summary><div id="packet-encoding"></div></details>
    <details><summary>How does the compiler find a shortest program?</summary>
      <p>Start with the identity map [0, 1, 2]. Try appending each command and apply it to all three entries. For instance, swap12 gives [0, 2, 1]. Following that with swap01 gives [1, 2, 0], the same increment used by the counter.</p>
      <p>A breadth-first search visits shorter programs first. Keep only the first visit to each map. Any later visit would have exactly the same possible continuations.</p>
      ${proof("PacketPrograms","Trit.realize",packetRevision,164)}
      ${proof("PacketPrograms","Trit.five_needed",packetRevision,174)}
      ${proof("PacketPrograms","Trit.automaton",packetRevision,275)}
    </details>
    <details><summary>What does Lean prove?</summary><div id="packet-proof"></div></details>
  </section>`;
}

function notes(machine, spec) {
  const {ticks, width, commands, states} = spec;
  $("#packet-encoding").innerHTML = `<p>The starting state begins at site 0. Put the first command immediately to its left, then the second to the left of that. Each command occupies ${width} cells. Read each packet from left to right, replacing A with <code>${A}</code> and B with <code>${B}</code>.</p>
    <div class="packet-words">${Object.entries(commands).map(([op,[word]]) => `<span>${op}</span><code>${word}</code>`).join("")}
      ${states.map((bits,i) => `<span>State ${i}</span><code>${bits}</code>`).join("")}</div>
    <p>Repeat the ${Object.keys(commands)[0]} packet farther left and fill the right with zeros. After initialization, only Rule 30 changes the row. The player stops at the end of your list.</p>
    <a class="source" href="./packets.json">Command and state tables →</a>`;
  $("#packet-proof").innerHTML = `<p>After k commands, read ${states[0].length} cells starting at site −${width-ticks}k on tick ${ticks}k. The bits encode the expected state and the entire unread stream remains ready for the next command. Between reads, the green guide interpolates the position.</p>
    <p>Lean checks each local transition and proves by induction that the invariant holds for every k. The browser limits the animation to ${maxOps} commands. The proof allows an indefinite stream, with only ${states.length} register states and no way to rewrite the remaining commands.</p>
    ${proof("Packet","Machine.orbit",packetRevision,289)}
    ${proof("PacketTables","Packet."+machine+"_valid",packetRevision,machines[machine][2])}`;
}

function table(spec) {
  const inputs = spec.states.map((_,i) => `<span>In ${i}</span>`).join("");
  return `<div class="packet-table-head"><span>Append</span>${inputs}</div>`+
    Object.entries(spec.commands).map(([op,[,results]]) => `<button data-append="${op}" aria-label="Append ${op}" title="${meaning[op]}">
      <span>${icon("plus",15)} ${op}</span>${results.map(n => `<b>${n}</b>`).join("")}</button>`).join("");
}

function trace(sim) {
  return sim.events.map(({tick,state},k) => `<button data-read="${k}" title="Tick ${tick}" aria-label="Jump to tick ${tick}, state ${state}">
    <span>${k ? sim.ops[k-1] : "Start"}</span><b>${state}</b></button>`).join("");
}

export function packetView({main, params, share, navTo, shareButton, intro, packets}) {
  main.innerHTML = intro("Packet machines","Run commands on one bit or a three-state register. The entire program is present at tick zero.",shareButton)+layout();
  const picker=$("#packet-machine"), start=$("#packet-start"), editor=$("#packet-ops");
  let machine, player, lastRead;
  const target=[1,1,0];
  const link = t => navTo("circuits",{demo:"packets",machine,state:player.sim.initial,ops:player.sim.ops.join(","),t});
  function compile() {
    const ops = compileTrit(packets.trit,target);
    for (const b of $$(".packet-matrix button"))
      b.setAttribute("aria-pressed",target[+b.dataset.input]===+b.dataset.output);
    $("#packet-length").textContent=`Shortest program · ${ops.length} command${ops.length===1?"":"s"}`;
    $("#packet-shortest").textContent=ops.join(" ") || "Identity · keep the input";
    return ops;
  }
  function display(s,t) {
    const {events,spec,ops}=s;
    const k=Math.floor(t/spec.ticks), done=k===ops.length, e=events[k];
    $(".packet-meter i").style.width=(done?100:(t-e.tick)*100/spec.ticks)+"%";
    if(!s.end)$("#scrub").style.setProperty("--pct","0%");
    if(lastRead===e)return;
    lastRead=e;
    $("#packet-time").textContent="Tick "+e.tick;
    $("#packet-state").textContent=e.state;
    $("#packet-site").textContent=`Sites ${e.site} to ${e.site+e.raw.length-1}`;
    $("#packet-bits").textContent=e.raw;
    const op=ops[done?k-1:k];
    $("#packet-step").textContent=done?"Program complete":`Command ${k+1} of ${ops.length}`;
    $("#packet-op").textContent=op ?? "Idle";
    $("#packet-rule").textContent=done ? (k ? events[k-1].state+" → " : "")+e.state :
      e.state+" → "+spec.commands[op][1][e.state];
    $("#packet-hint").textContent=done ? (k ? "Final state after "+t+" ticks." : "The empty program keeps the input.") : meaning[op];
    for(const b of $$("[data-read]")){
      b.classList.toggle("past",+b.dataset.read<k);
      b.setAttribute("aria-current",+b.dataset.read===k?"step":"false");
    }
  }
  function load(name,state,ops,t=0,run=false,keepDraft=false) {
    const spec=packets[name], sim=packet(spec,state,ops);
    if(machine!==name) {
      machine=picker.value=name;
      start.innerHTML=options(spec.states.map((_,i)=>[i,i]));
      $("#packet-clock").textContent=spec.ticks+" ticks per command";
      $("#packet-intro").textContent=machines[name][3];
      $("#packet-table").innerHTML=table(spec);
      notes(name,spec);
    }
    start.value=state;
    if(!keepDraft){
      editor.value=ops.join(" ");
      $("#packet-error").textContent="";
    }
    $("#packet-reads").innerHTML=trace(sim);
    if(name==="trit" && !keepDraft){
      for(let i=0;i<3;i++)target[i]=ops.reduce((s,op)=>spec.commands[op][1][s],i);
      compile();
    }
    if(player){
      player.tps=spec.ticks/2;
      player.load(sim,t);
      history.replaceState(null,"",link(player.tick));
    }else{
      player=new Player(sim,display,spec.ticks/2);
      if(t)player.seek(t);
    }
    player.scrub.disabled=player.playButton.disabled=!sim.end;
    if(run && sim.end)player.play();
  }
  function execute(name,state,ops) {
    load(name,state,ops,0,true);
    if($(".packet").getBoundingClientRect().top<0)$(".packet").scrollIntoView({block:"start"});
  }
  picker.onchange=()=>load(picker.value,0,machines[picker.value][1]);
  start.onchange=()=>load(machine,+start.value,player.sim.ops,player.tick,false,true);
  $("#packet-count").onclick=()=>execute("cycle",0,machines.cycle[1]);
  $("#share").onclick=()=>share(link(player.tick));
  $("#packet-reads").onclick=e=>{
    const b=e.target.closest("[data-read]");
    if(b)player.seek(player.sim.checkpoints[+b.dataset.read]);
  };
  $("#packet-table").onclick=e=>{
    const b=e.target.closest("[data-append]");
    if(!b)return;
    const ops=split(editor.value);
    if(ops.length>=maxOps){$("#packet-error").textContent=`Use up to ${maxOps} commands.`;return;}
    editor.value=[...ops,b.dataset.append].join(" ");
    editor.scrollTop=editor.scrollHeight;
    $("#packet-error").textContent="";
  };
  $("#packet-clear").onclick=()=>{editor.value="";editor.focus();$("#packet-error").textContent="";};
  editor.oninput=()=>{$("#packet-error").textContent="";};
  $("#packet-editor").onsubmit=e=>{
    e.preventDefault();
    try{execute(machine,+start.value,split(editor.value));}
    catch(err){$("#packet-error").textContent=err.message;}
  };
  for(const b of $$(".packet-matrix button"))b.onclick=()=>{
    target[+b.dataset.input]=+b.dataset.output;
    compile();
  };
  $("#packet-compile").onclick=()=>execute("trit",+start.value,compile());
  compile();
  const name=Object.hasOwn(machines,params.get("machine"))?params.get("machine"):"cycle";
  const state=+params.get("state"), ops=params.has("ops")?split(params.get("ops")):machines[name][1];
  const valid=ops.length<=maxOps && ops.every(op=>Object.hasOwn(packets[name].commands,op));
  load(name,packets[name].states[state]?state:0,valid?ops:machines[name][1],+params.get("t")||0,!params.has("t")&&!reduceMotion.matches);
  return player;
}
