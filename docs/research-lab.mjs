import {joinExample,attachJoin} from "./join-lab.mjs";
import {fanoutExample,attachFanout} from "./fanout-lab.mjs";
import {bankExample,bankLast} from "./bank-lab.mjs";
import {strikeExample,strikeTick,strikeStep} from "./strike-lab.mjs";
import {researchPath} from "./research-links.mjs";
import {contact} from "./contact.mjs";
import {latchTable,record} from "./track-engine.mjs";

const repo="https://github.com/skryl/rule30/blob/main/";
const source=(file,title)=>`<a href="${repo}${researchPath(file)}">${title} →</a>`;
const latch=(word,title)=>`<a href="#simulator?computer=eight&run=latch&bits=${record(word)}&k=201">${title} →</a>`;
const digit=(value,i)=>`<span${i?" class=\"lit\"":""}>${value}</span>`;
const bits=s=>`<div class="lab-bits">${Array.from(s,b=>digit(b,b==="1")).join("")}</div>`;
const choices=(id,names,selected)=>`<div class="lab-choices">${names.map(([key,title])=>
  `<button type="button" data-${id}="${key}" aria-pressed="${key===selected}">${title}</button>`).join("")}</div>`;
const card=(copy,graphic,links)=>`<div class="lab-copy">${copy}<div class="lab-links">${links}</div></div><div class="lab-graphic">${graphic}</div>`;

// Direct three-slot Rule 30 measurements, one for each five-letter word.
// The digits are the cells at (tick, site) (593396,168), (593396,169),
// (593404,165). A high at the first and a low at the third trip the latch.
// A separate literal command replay below computes the comparison target.
const contacts=[
  "110","011","110","011","011","011","011","011",
  "110","011","011","011","011","001","111","011",
  "111","011","011","011","011","111","011","011",
  "011","110","011","011","011","110","011","011"
];
export function alarmTrial(i){
  const word=i.toString(2).padStart(5,"0"),rules=latchTable();
  let queue=record(word);
  for(let k=0;k<200;k++)queue=queue.slice(1)+(queue[0]==="1"?rules[k%8]:"");
  const taps=contacts[i],trip=taps[0]+taps[2]==="10";
  return {word,taps,trip,length:queue.length,agrees:trip===(queue.length===8)};
}
const trials=contacts.map((_,i)=>alarmTrial(i));

function alarm(i=29){
  const {word,taps,trip,length,agrees}=trials[i];
  return card(
    `<p>Yes, if it can only occur on a halting run. A small four-state queue now has this property. At site −881, an 18-sample pattern starts 70,515 ticks after the queue first becomes empty. It recurs every 524,288 ticks and never occurs on an infinite live run.</p>
     <details class="lab-method"><summary>How to recognize a report</summary>
       <p>Try every starting tick. Read a high at offsets 82 + 505i for i from 0 through 7 and a low at offset 486. Repeat the nine tests 113,211 ticks later at the same site. The last sample is at offset 116,828.</p>
       <p>A time-only reader can also check a single cell on this small queue. Every 524,288 ticks, at offset 69,556, it reads site −8. At other ticks it reads a site known to be zero, chosen from a fixed table by the tick number. A 1 then reports an empty queue. The addresses never depend on the program or input.</p>
       <p>One replay goes from queue 11 to 1 to 0 to empty. It gives reports at ticks 1,643,379 and 2,167,667. Changing just site 9 removes every report in the first 2,621,440 tested starts.</p>
     </details>
     <p>An eight-rule program for parity now has a fixed halt signal on every input length. Watch site 2. A zero now and another 12 ticks earlier certify exhaustion. A generated bit controls the outcome. <a href="#simulator?computer=eight&run=parity&t=521679">Inspect the two zeros →</a></p>
     <p>A separate eight-rule program generates a flag whenever its input contains a 1. The queue keeps running. A <a href="#simulator?computer=eight&run=late&t=16702">late listener</a> can test seven fixed cells in one row against the 11 patterns of the quiet background.</p>
     <p>A reader can verify candidate histories for the eight-rule table using the current row. The search for an alarm at fixed sites continues. In a smaller eight-rule experiment a physical trigger agrees with the queue-length test on <strong>29 of 32</strong> inputs. The looping <code>11101</code> and terminal <code>00000</code> give identical repeated signals once the trigger is stored. Counting more pulses cannot distinguish them.</p>`,
    `<div class="lab-key"><h3>Five-letter input</h3><span>3 mismatches</span></div>
     <div class="lab-grid">${trials.map((q,j)=>`<button type="button" data-trial-id="${j}" aria-pressed="${j===i}" ${q.agrees?"":'class="miss"'} aria-label="${q.word}, ${q.agrees?"agrees":"disagrees"}">${q.word}</button>`).join("")}</div>
     <div class="lab-metrics" role="status"><div>Queue at 200<b>${length} bits</b></div><div>Trigger<b>${trip?"Fired":"Quiet"}</b></div><div>Comparison<b${agrees?"":' class="miss"'}>${agrees?"Match":trip?"False positive":"Miss"}</b></div></div>
     <p>Target length 8 at command 200. Sites 168 and 165 read <code>${taps[0]+taps[2]}</code> at ticks 593,396 and 593,404. Only <code>10</code> trips the receiver. Amber marks disagreements with this finite test.</p>
     ${latch(word,"Run "+word+" with the external reader")}`,
    source("DOUBLE_RELAY_BOBBIN_TRACK_LATCH","Repeating queue")+`<a href="#proof?lab=timing">Try timing alone →</a>`);
}

// Swift Ring. The two physical alarms in each block of eight turns have
// the same total count on every input. Their spacing distinguishes XOR.
export function pulseTrain(pair){
  const first={"00":4,"01":1,"10":7,"11":3}[pair];
  const gap=pair[0]===pair[1]?2:1;
  return Array.from({length:16},(_,i)=>Number(i%8===first||i%8===(first+gap)%8)).join("");
}
function timing(pair="01"){
  const train=pulseTrain(pair),odd=train.includes("11");
  return card(
    `<p>Translate a two-counter program into an eight-rule cyclic tag system. In this version, after a halt the queue returns to <code>10000000</code> at phase zero every 40 commands. A listener can start at any pulse in this cycle and report within <strong>61 pulses</strong>. It has no access to the queue.</p>
     <p>The moving reader still provides the dates. A listener on the unedited row needs a physically recognizable stream. Counting more confirmations cannot cure a wrong signal that repeats forever.</p>`,
    `<h3>Worst late start · 00000</h3>
     <div class="lab-highlights"><div><b>201</b>Start listening</div><div><b>261</b>First report</div><div><b>60</b>Elapsed gaps</div></div>
     <p>Reduce each gap modulo 7. Accept 0, 1, 2 or 4. Gaps 240, 250 and 260 form the first accepted triple ten gaps apart after restarting at pulse 201.</p>
     <h3 class="lab-ring">A fixed column · two-bit XOR</h3>
     ${choices("ring",["00","01","10","11"].map(x=>[x,x]),pair)}
     ${bits(train)}
     <p>Site −5,590 · 16 turns. Each 1 represents a recognized pulse. The gaps alternate between ${odd?"1 and 7":"2 and 6"} turns of 69,537 ticks. XOR is ${Number(odd)}. The pulses here are autonomous, on a separate two-bit machine.</p>`,
    latch("00000","Inspect all 60 gaps")+latch("00100","Compare a live loop"));
}

function five(ab="00"){
  const halt=ab==="00";
  return card(
    `<p>The five-rule cyclic tag system can run a finite NAND circuit. It can also flip two bits for a chosen number of sweeps, then use any of the 16 Boolean tests to decide whether to empty its queue.</p>
     <p>On every initial tape with at most two ones, a <a href="#simulator?computer=bobbin&run=limited">fixed detector at site 2</a> signals eventual exhaustion. The positions of those ones and the tape length modulo 5 give just 155 cases. This covers all four NAND inputs.</p>
     <p>In this example the test is AND after three sweeps. Changing one operand selects between exhaustion and a loop. A four-state counter can also run for a prescribed number of rounds before branching. The moment of that branch is still programmed in advance.</p>`,
    `<h3>Initial operands</h3>${choices("pair",[["00","00"],["10","10"]],ab)}
     <div class="lab-highlights">${Array.from({length:4},(_,i)=>`<div><b>${i%2?halt?"11":"01":ab}</b>Sweep ${i}</div>`).join("")}</div>
     <p>${halt?"11 passes AND. The last bit leaves at command 919.":"01 fails AND. The queue 01000 has the same phase at commands 1,161 and 1,171. It repeats forever."}</p>
     <a href="#simulator?computer=bobbin&run=release${ab}&k=700">Step through the five rules →</a>`,
    source("FORWARD_LOOM_BOBBIN_CIRCUIT","NAND circuit"));
}

const truth=["False","NOR","¬A ∧ B","¬A","A ∧ ¬B","¬B","XOR","NAND","AND","XNOR","B","A → B","A","B → A","OR","True"];
let tables;
function logic(axis="column",gate=7){
  tables??=contact();
  const values=tables[axis],column=axis==="column",pos=values.indexOf(gate);
  const where=column?"Tick "+(3516+pos).toLocaleString("en-US")+" · site −1,194":"Site −"+(1128-pos).toLocaleString("en-US")+" · tick 3,465";
  return card(
    `<p>Simulating another cellular automaton requires repeating local logic. Here is one step toward that goal. Change two input cells at sites 15 and 54. Evolve the four resulting rows under Rule 30. At site −1,194, <strong>16 consecutive ticks</strong> give all 16 possible two-input gates. One horizontal strip also contains the full set.</p>
     <p>This page computes the four dependency cones from the initial bits. Select a gate to see its output for each input. A separate three-input run found all 256 functions at site −725. A full adder writes both carry and sum at tick 14,525. Repeating that process indefinitely remains open.</p>`,
    `<h3>Read the gates in order</h3>${choices("axis",[["column","One site"],["strip","One tick"]],axis)}
     <div class="lab-grid gate-grid">${values.map(g=>`<button type="button" data-function="${g}" aria-pressed="${gate===g}">${truth[g]}</button>`).join("")}</div>
     <div class="lab-key"><strong>${truth[gate]}</strong><span>${where}</span></div>
     <div class="lab-highlights">${["00","01","10","11"].map((s,i)=>`<div>Input ${s}<b>${(gate>>i)&1}</b></div>`).join("")}</div>`,
    `<a href="#simulator">Program two bits →</a><a href="#proof?route=memory">Storage questions →</a>`);
}

function storage(){
  return card(
    `<p>Start with the pair <code>11</code>. Each fresh bit d generates <code>Z = d XOR (A AND B)</code> and leaves the pair <code>(B, Z)</code> for the next operation. Later operations use both stored bits.</p>
     <p>At tick 55,076, seven cells recover both starting bits and five writes. The decoder uses the schedule and the known background. The active writer still needs a way to retrieve an arbitrarily old answer by itself.</p>`,
    `<h3>Input 01011 · initial pair 11</h3>
     <p>Raw samples at tick 55,076</p>${bits("0000101")}
     <p>Decoded initial pair and five answers</p>${bits("1110011")}
     <p>The sample sites are 55,295 · 55,285 · 44,530 · 31,990 · 19,450 · 6,910 · −5,630.</p>`,
    `<a href="#proof?lab=return">Test the returning signal →</a>`);
}

function feedback(){
  return card(
    `<p>Two ordinary Rule 30 runs share a fixed receiver. Changing only site 8 changes which signals return during 13 observation slots. One run produces a single alarm at tick <strong>1,401,975</strong>.</p>
     <p>Each run contains 26 expected clock pulses. The second misses one pulse at tick 1,401,905. Flipping the first pickup on either run produces the same later alarm. These finite tests show input sensitivity. A full feedback loop still needs a proof that each returned bit controls the next operation.</p>`,
    `<h3>13 pickups · site 220</h3>
     <p>Input 101001 · no alarm in the window</p>${bits("0001000110000")}
     <p>Input 001001 · one alarm</p>${bits("1100010011000")}
     <p>All detector starts through tick 1,802,372 were checked in each run.</p>`,
    `<a href="#proof?route=tags">Queue checklist →</a>`);
}

// Simulate one physical row on a complete light cone. The moving boundary
// is read from matching pairs. It never changes the simulated cells.
export function stripReturns(operand){
  if(!/^[01]{3}$/.test(operand))throw new RangeError("Expected three bits");
  const seed="0010"+operand+"00101";
  const maxTick=8, minX=1-maxTick, span=seed.length+maxTick;
  let cells=Array.from({length:span+maxTick-minX+1},(_,index)=>{
    const x=minX+index;
    return x<1?Number(x%2===0):Number(seed[x-1]??0);
  });
  const rows=[];
  for(let tick=0;tick<=maxTick;tick++){
    const at=x=>cells[x-minX-tick];
    const end=seed.length+tick;
    let start=1;
    while(start+1<=end&&!at(start)&&at(start+1))start+=2;
    const word=cells.slice(start-minX-tick,end-minX-tick+1).join("");
    rows.push({tick,start,word});
    if(tick>2&&word.startsWith("00"))return rows;
    cells=cells.slice(1,-1).map((c,x)=>cells[x]^(c|cells[x+2]));
  }
  throw new Error("No second return");
}

function stripExample(operand="001"){
  const rows=stripReturns(operand),middle=rows[2],last=rows.at(-1);
  const delta=last.word.length-middle.word.length;
  const width=Math.max(...rows.map(r=>r.start+r.word.length-1));
  const grid=rows.map(({tick,start,word})=>{
    const line=Array.from({length:width},(_,index)=>{
      const x=index+1,active=x>=start&&x<start+word.length;
      const cell=active?word[x-start]:Number(x<start&&x%2===0);
      const mark=(tick===0&&x>=5&&x<=7)||(tick===2&&x===5);
      return '<span class="'+(active?"active ":"")+(mark?"marked ":"")+(+cell?"on":"")+'">'+cell+'</span>';
    });
    return '<div aria-label="Tick '+tick+', active word '+word+'"><b>'+tick+'</b>'+line.join("")+'</div>';
  }).join("");
  const change=delta>0?"Grows by "+delta:delta<0?"Shrinks by "+(-delta):"Unchanged";
  return card(
    '<p>Change the three highlighted inputs. At tick 2 the head has written a new bit in their place. It reads that bit to decide how the word changes next.</p>'+
    '<p>Watch the <strong>00</strong> header return twice. Each line is one Rule 30 tick. Dim digits have settled into the alternating background or lie in the blank region.</p>'+
    '<p>All cells evolve together. The moving head can repeat this operation on a growing word. How to store an arbitrary program there is open.</p>',
    '<div class="lab-key">Input bits <span>e f g</span></div><div class="lab-grid">'+
      Array.from({length:8},(_,i)=>i.toString(2).padStart(3,"0")).map(s=>
        '<button type="button" data-strip-input="'+s+'" aria-pressed="'+(operand===s)+'">'+s+'</button>').join("")+
    '</div><div class="strip-trace" style="--strip-width:'+width+'">'+grid+'</div>'+
    '<div class="lab-metrics" aria-live="polite"><span>Bit at tick 2<b>'+middle.word[4]+'</b></span>'+
    '<span>Next return<b>Tick '+last.tick+'</b></span><span>Second step<b>'+change+'</b></span></div>',
    '<a href="'+repo+'research/bobbin/logic_return/PrimeSwitchStripHead.md">All seven transitions →</a>');
}

// Each example belongs to the approach it informs. Keep the original
// link keys so bookmarked examples still open directly inside the page.
const examples=[
  ["tags","alarm","Can one signal certify a halt?",alarm],
  ["tags","five","How five rules branch on a computed bit",five],
  ["words","join","Bring eight gate chains onto one path",joinExample],
  ["words","fanout","Send one result to 44 receivers at once",fanoutExample],
  ["words","bank","Keep or erase a bit 88 cells away",bankExample],
  ["words","strip","Watch a new bit steer the next write",stripExample],
  ["simulation","logic","All 16 two-input logic gates at one site",logic],
  ["counters","timing","Detecting a simulated halt from pulse timing",timing],
  ["memory","strike","Inspect 128 gates on three moving bits",strikeExample],
  ["memory","storage","Recover five writes from a single row",storage],
  ["memory","return","Does a signal reach its own input?",feedback]
];
export function examplesFor(route){
  return examples.filter(([parent])=>parent===route).map(([,id,title])=>
    `<details class="lab">
      <summary data-lab="${id}"><span>Example</span>${title}</summary>
      <div class="lab-content"></div>
    </details>`).join("");
}

export function attachExamples(root){
  const open=new Map();
  for(const [,id,,render] of examples){
    const heading=root.querySelector('[data-lab="'+id+'"]');
    const region=heading.parentElement,panel=region.querySelector(".lab-content");
    let bankQ=0,bankTime=44;
    let axis="column",gate=7,strikeBits="110",strikeTime;
    function load(){
      if(!panel.childElementCount)panel.innerHTML=render();
    }
    region.ontoggle=()=>{if(region.open)load();};
    panel.onclick=e=>{
      const b=e.target.closest("button");
      if(!b)return;
      const d=b.dataset;
      let selected;
      if(id==="bank"){
        if(d.bankQ!==undefined)bankQ=+d.bankQ;
        else if(d.bankJump!==undefined)bankTime=+d.bankJump;
        else if(d.bankStep)bankTime=Math.max(0,Math.min(bankLast,bankTime+Number(d.bankStep)));
        else return;
        const key=b.getAttributeNames().find(name=>name.startsWith("data-bank-"));
        panel.innerHTML=bankExample(bankQ,bankTime);
        const focus=panel.querySelector("["+key+'="'+b.getAttribute(key)+'"]');
        (focus.disabled?panel.querySelector("[data-bank-step]:enabled"):focus).focus({preventScroll:true});
        return;
      }
      if(id==="strike"){
        strikeTime??=strikeTick(64);
        if(d.strikeInput)strikeBits=d.strikeInput;
        else if(d.strikeGate!==undefined)strikeTime=strikeTick(+d.strikeGate);
        else if(d.strikeStep)strikeTime+=+d.strikeStep;
        else if(d.strikeSwitch!==undefined){
          const {code}=strikeStep(strikeBits,strikeTime);
          strikeTime=strikeTick(code^(1<<+d.strikeSwitch));
        }else return;
        const k=b.getAttributeNames().find(name=>name.startsWith("data-strike-"));
        panel.innerHTML=strikeExample(strikeBits,strikeTime);
        const where=panel.querySelector("["+k+'="'+b.getAttribute(k)+'"]');
        (where.disabled?panel.querySelector("[data-strike-step]:enabled"):where).focus({preventScroll:true});
        return;
      }
      if(d.stripInput){
        panel.innerHTML=stripExample(d.stripInput);
        selected="[data-strip-input]";
      }else if(d.trialId!==undefined){
        panel.innerHTML=alarm(+d.trialId);
        selected="[data-trial-id]";
      }else if(d.pair){
        panel.innerHTML=five(d.pair);
        selected="[data-pair]";
      }else if(d.ring){
        panel.innerHTML=timing(d.ring);
        selected="[data-ring]";
      }else if(d.axis||d.function!==undefined){
        if(d.axis)axis=d.axis;
        if(d.function!==undefined)gate=+d.function;
        panel.innerHTML=logic(axis,gate);
        selected=d.axis?"[data-axis]":"[data-function]";
      }else return;
      panel.querySelector(selected+'[aria-pressed="true"]')?.focus({preventScroll:true});
    };
    if(id==="join")attachJoin(panel);
    if(id==="fanout")attachFanout(panel);
    open.set(id,()=>{
      load();
      region.open=true;
      region.scrollIntoView({block:"start"});
      heading.focus({preventScroll:true});
    });
  }
  return key=>open.get(key);
}
