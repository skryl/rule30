// Run with node tests/site/site.mjs from the repository root. No browser required.
import "./site_snapshot.mjs";
import "./test_five_feedback.mjs";
import "./test_bank_lab.mjs";
import "./test_join_lab.mjs";
import "./test_fanout_lab.mjs";
import "./test_counter_feedback.mjs";
import "./site_bobbin.mjs";
import "./site_reader.mjs";
import "./site_universal.mjs";
import "./site_programs.mjs";
import "./site_counters.mjs";
import "./site_ping.mjs";
import "./site_span.mjs";
import {wake, history as wakeHistory, probe as wakeProbe} from "../../docs/wake-engine.mjs";
import {loop} from "../../docs/loop-engine.mjs";
import {moving, act, compileMoving, MAX_ROUNDS} from "../../docs/moving-engine.mjs";
import {packet, compileTrit, maxOps} from "../../docs/packet-engine.mjs";
import {weighted, MAX_SIGNS} from "../../docs/weighted-engine.mjs";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {queue, branches} from "../../docs/queue.mjs";
import { spawnSync } from "node:child_process";
import { GATES, INPUTS, PRINT, program, experiment, evolve } from "../../docs/engine.mjs";

import {approaches,proof,proofRevision} from "../../docs/research.mjs";
import {roadmap} from "../../docs/proof-view.mjs";
import {stripReturns} from "../../docs/research-lab.mjs";
import {strikeStep,strikeTick,strikeLast} from "../../docs/strike-lab.mjs";

// Full Rule 30 light cones on all eight initial inputs. Compare every
// transition with the seven control bits indexed by the current input.
{
  assert.equal(strikeTick(64),1579);
  assert.deepEqual(strikeStep("110",1579),
    {code:64,before:"110",after:"111",windows:["100","100","001"]});
  const first=new Map();
  let transitions=0;
  for(let t=0;t<=strikeLast;t++){
    const current=new Set(),next=new Set();
    for(let s=0;s<8;s++){
      const word=s.toString(2).padStart(3,"0");
      const {before,after,code,windows}=strikeStep(word,t);
      current.add(before);
      next.add(after);
      if(!first.has(code))first.set(code,t);
      const [x,y]=[...before].map(Number);
      for(const [i,j] of [0,1+x,3+2*x+y].entries()){
        assert.equal(+before[i]^(code>>j&1),+after[i]);
        assert.equal(before[i],windows[i][0]);
        assert.equal(30>>parseInt(windows[i],2)&1,+after[i]);
      }
      if(t===0)assert.equal(before,word);
      if(t===964)assert.equal(before,word.slice(0,2)+(+word[2]^(s>=6)));
      transitions++;
    }
    assert.equal(current.size,8);
    assert.equal(next.size,8);
  }
  assert.equal(first.size,128);
  assert.equal(Math.max(...first.values()),7992);
  for(const [code,t] of first)assert.equal(strikeTick(code),t);
  assert.throws(()=>strikeStep("1x0",1),RangeError);
  assert.throws(()=>strikeStep("000",strikeLast+1),RangeError);
  assert.throws(()=>strikeTick(-1),RangeError);
  console.log("Strike verified",transitions,"physical transitions and",first.size,"gates.");
}

// Cross-check the live light-cone display against the independently
// replayed strip examples. Each run starts at the same physical site.
{
  const ends=["001000111011011","000101000101","00001100000101","00011000100101",
    "001110001011011","001110100111011","001110110011011","000101001111011"];
  for(let i=0;i<8;i++){
    const rows=stripReturns(i.toString(2).padStart(3,"0"));
    const last=rows.at(-1);
    assert.equal(rows[0].start,1);
    assert.equal(rows[2].word[4],i===0||i>=4?"1":"0");
    assert.deepEqual(rows.filter(r=>r.word.startsWith("00")).map(r=>r.tick),[0,2,last.tick]);
    assert.equal(last.word,ends[i]);
    assert.equal(last.start,i===1?7:3);
  }
  assert.throws(()=>stripReturns("0101"),RangeError);
}

// Each result has one home in the index and a line in a specific revision.
// Keep the proof inventory separate from counts of runnable circuits.
{
  const ids=["tags","counters","words","memory","complexity","simulation","arithmetic","misc"];
  assert.deepEqual(approaches.map(route=>route.id),ids);
  assert.match(proofRevision,/^[a-f0-9]{40}$/);
  const titles=new Set(),sources=new Set();
  for(const {id,summary,needs,groups} of approaches){
    assert(summary&&groups.length>0);
    if(id==="misc")assert.equal(needs,undefined);
    else assert(needs.length>0&&needs.every(([step,text])=>step&&text));
    for(const [topic,entries] of groups){
      assert(topic&&entries.length>0);
      for(const [title,note,ref,demo] of entries){
        assert(title&&note&&!titles.has(title),title);
        titles.add(title);
        const [,link]=proof(...ref).match(/href="([^"]+)"/);
        assert.match(link,/^https:\/\/github\.com\/skryl\/rule30\/blob\/[a-f0-9]{40}\/Rule30\/[\w/]+\.lean#L[1-9]\d*$/);
        assert(!sources.has(link),link);
        sources.add(link);
        if(demo)assert.match(demo,/^(circuits\?|simulator\?|feedback$|instructions$)/);
      }
    }
  }
  assert.equal(titles.size,2444);
  assert.equal(roadmap().match(/class="proof-item"/g).length,titles.size);
}

const cases = [];
function check(sim, kind, data, arg) {
  let frames=[];
  for (let t=0;t<=sim.end;t++) {
    const x=Math.floor(sim.center(t))-12;
    frames.push([x,sim.read(t,x,25)]);
    if(t<sim.pulses.length) assert.equal(sim.cell(t,-1-t)+2*sim.cell(t,-t),Number(sim.pulses[t]));
  }
  cases.push({kind,data,arg,frames,seed:sim.seed});
}
for(const g of GATES){
  for(const ab of INPUTS) {
    const s=program(g.hex,ab);
    check(s,"program",ab,g.hex);
    assert.equal(s.output,String(parseInt(g.hex,16) >> INPUTS.indexOf(ab) & 1));
  }
  const input="11010100101", gate=parseInt(g.hex,16);
  const s=experiment("unary",input,gate);
  check(s,"unary",input,gate);
  let state=+input[0];
  for (let i=1;i<input.length;i++) {
    state=(gate>>(state+2*Number(input[i])))&1;
    assert.equal(s.observe(i)[1],state);
  }
}
assert.equal(PRINT.length,56);
assert.equal(new Set(PRINT).size,16);
for (const ab of INPUTS) {
  const s=program(PRINT,ab);
  assert.equal(s.end,316);
  assert.equal(s.seed.data.length,8856);
  assert.equal(s.state(316),"00");
  const bytes=s.output.match(/.{8}/g).map(group=>parseInt(group,2));
  assert.equal(String.fromCharCode(...bytes.slice(1)),"ULE 30");
  if(ab==="11")assert.equal(String.fromCharCode(...bytes),"RULE 30");
  assert.deepEqual(s.checkpoints.filter((_,i)=>i&&i%8===0),[27,82,137,188,226,273,316]);
  check(s,"program",ab,PRINT);
}
for(const raw of ["","G","1/2","".padStart(129,"A")]) assert.throws(()=>program(raw,"00"));
assert.throws(()=>program("3","1"));
assert.equal(program("6 6\n66","00").ops.map(op=>op.after).join(","),"10,01,11,00");
for(const ab of INPUTS) {
  const s=experiment("carrier",ab);
  check(s,"carrier",ab);
  for(const t of s.checkpoints.slice(1)) assert.equal(s.observe(t)[1],(+ab[0]&+ab[1])^(t>4));
  for(const x of ["0","1"]) {
    const toffoli=experiment("toffoli",x+ab);
    check(toffoli,"toffoli",x+ab);
    for(const t of toffoli.checkpoints) assert.equal(toffoli.observe(t)[1],(+x^((t/2)%2&+ab[0]&+ab[1]))+ab);
  }
}
for(const input of ["00","11","010","11010011"]) {
  const s=experiment("nand",input);
  check(s,"nand",input);
  let b=+input[0];
  for(let i=1;i<input.length;i++) {
    b=1-(b&+input[i]);
    assert.equal(s.observe(7+12*(i-1))[1],b);
  }
  for(let k=0;k<=4;k++) assert.equal(s.observe(s.end-16+4*k)[1],b);
}
for(const input of ["0","1","01011"]) {
  const s=experiment("wire",input);
  check(s,"wire",input);
  for(let t=0;t<=s.end;t++) assert.equal(s.observe(t)[1],t%48?"Quiet":input[t/48]??"Blank");
}
for(const input of ["0","1","01","010","0110"]) {
  const s=experiment("copies",input);
  check(s,"copies",input);
  for(let t=0;t<=s.end;t++) assert.equal(s.observe(t)[1],input+" · "+input);
  const q=experiment("counter",input);
  check(q,"counter",input);
  const initial=parseInt(q.observe(0)[1]);
  for(let t=1;t<=q.end;t++) assert.equal(parseInt(q.observe(t)[1]),(initial+t)%(1<<input.length));
}

// Python constructs the entire input patch and evolves in fixed physical
// coordinates. Compare a moving window at every tick, including transients.
const result=spawnSync(process.env.PYTHON??"python3",["tests/site/site_reference.py"],{input:JSON.stringify(cases),encoding:"utf8"});
if(result.error)throw result.error;
assert.equal(result.status,0,result.stderr);
console.log(result.stdout.trim());

// Compare each ordinary and diagnostic run (including the first sample
// outside the advertised horizon) to the independent Python replay.
const templates=JSON.parse(readFileSync(new URL("../../docs/queues.json",import.meta.url)));
const expected=spawnSync(process.env.PYTHON??"python3",["-c",[
  "import json",
  "from research.general.feedback import stationary",
  "for p in stationary.fixtures():",
  "    for bits, flags in p.cases():",
  "        print(json.dumps([p.n, bits, flags, list(p.replay(bits, flags, extra=1))]))"
].join("\n")],{encoding:"utf8"});
assert.equal(expected.status,0,expected.stderr);
const checks=expected.stdout.trim().split("\n").map(line=>JSON.parse(line));
let total=0;
for(const [n,input,flags,reference] of checks) {
  const fixture=templates.find(p=>p.n===n);
  const s=queue(fixture,input,flags);
  assert.deepEqual(s.events.map(({raw,second,...e})=>e),reference);
  total+=reference.length-1;
  for (const [t,j] of s.flips) {
    const [a,b,c]=[j-1,j,j+1].map(x=>s.cell(t,x));
    assert.equal(s.cell(t+1,j),a^((1-b)|c));
  }
  if (s.separation&&input.slice(1)==="1111") {
    for(const [step,j] of [[1,n],[n,1],[n+1,n]])assert.equal(s.events[step].second[j],"0");
  }
}
assert.equal(total,854);
assert.throws(()=>queue(templates[1],"0100",1));
assert.deepEqual(branches(templates[0],"101"),[0,1]);
console.log("All "+checks.length+" queue traces match Python at "+total+" verified checkpoints and the extra samples");

const loops=spawnSync(process.env.PYTHON??"python3",["-c",[
  "import json",
  "from research.general.loop import loop",
  "for n in range(8):",
  "    bits = format(n, '03b')",
  "    for right in ['0','1','01','1011','1100101']:",
  "        for flips in [[],[0],[17],[0,2,4,16,30]]:",
  "            print(json.dumps([bits, right, flips, list(loop.replay(bits, 32, right, flips))]))"
].join("\n")],{encoding:"utf8",maxBuffer:4000000});
assert.equal(loops.status,0,loops.stderr);
const runs=loops.stdout.trim().split("\n").map(line=>JSON.parse(line));
for(const [bits,right,flips,events] of runs) {
  const sim=loop(bits,32,right,flips);
  assert.deepEqual(sim.events,events);
  for(const e of events)assert.equal(sim.at(e.tick).bit,e.bit);
}
assert.equal(runs.length,160);
console.log("Checked "+runs.length+" selector and feedback loop trajectories against Python");

// Compute with the integer X+2Y, independently of the bitwise update in
// the example picker. An edit is applied only after its physical sample.
function checkMoving(options) {
  const sim=moving(options);
  const {mode,bits,code,right,rounds,edit}=options;
  const commands=mode==="program"?code:(mode==="counter"?"0":"1").repeat(rounds);
  const flips=new Map();
  if(edit){
    const k=Number(edit.slice(1));
    flips.set(4*k+(edit[0]==="Z"?2:0),{X:0,Y:4,Z:2}[edit[0]]-2*k);
  }
  assert.deepEqual(sim.flips,flips);
  assert.equal(sim.end,4*commands.length);
  assert.equal(sim.events.length,commands.length+1);
  assert.equal(sim.read(0,5,right.length),right);
  if(mode==="program"){
    assert.equal(sim.seed.start,-6*code.length);
    assert.equal(sim.seed.data,compileMoving(code)+bits[0]+"110"+bits[1]);
    assert.equal(sim.seed.left,"0");
  }else assert.equal(sim.read(0,-12,12),mode==="counter"?"010001001110":"111011101110");
  let value=INPUTS.indexOf(bits);
  for(const [k,e] of sim.events.entries()) {
    const before=value, xy=INPUTS[before], c=commands[k], tick=4*k, site=0-2*k;
    const flip=edit&&Number(edit.slice(1))===k?edit[0]:null;
    const word=xy[0]+"110"+xy[1];
    const command=c?c+"01110":null;
    if(flip==="X")value^=1;
    if(flip==="Y")value^=2;
    const xor=c?Number(value===1||value===2):null;
    assert.deepEqual(e,{k,tick,site,word,xy,command,xor,flip,value:before});
    assert.equal(sim.read(tick,site,5),word);
    if(!c)break;
    assert.equal(sim.read(tick,site-6,6),command);
    assert.equal(sim.cell(tick+2,site+2),xor);
    const predicted=act(INPUTS[value],c);
    if(c==="0")value=(value+3)%4;
    else if(value%2===0)value^=2;
    assert.equal(predicted,INPUTS[value]);
    if(flip==="Z")value^=2;
    assert.equal(sim.cell(tick+4,site+2),xor^Number(flip!=="Z"));
  }
  return value;
}
const effects=new Set();
for(let n=2;n<128;n++) {
  // Drop the sentinel 1 to enumerate all nonempty binary programs up to six steps.
  const code=n.toString(2).slice(1);
  const map=INPUTS.map(bits=>checkMoving({mode:"program",bits,code,right:"0"}));
  assert.equal(new Set(map).size,4);
  if(code.length<=3)effects.add(map.join(""));
  else assert(effects.has(map.join("")));
}
assert.equal(effects.size,8);
for(const mode of ["counter","cnot","program"])for(const bits of INPUTS)
  for(const right of ["0","1","1011"])for(const edit of [null,"X0","Y4","Z7","Z31"])
    checkMoving({mode,bits,right,edit,rounds:32,code:"01001101".repeat(4)});
assert.throws(()=>moving({rounds:MAX_ROUNDS+1}));
assert.throws(()=>moving({mode:"program",code:"101A"}));
assert.throws(()=>moving({mode:"program",code:"01",edit:"X2"}));
console.log("Checked all eight moving register effects and X, Y and XOR interventions");

// relay.py builds its own seed, evolves packed rows and enumerates the
// reachable maps. Compare every shortest representative on every input, plus
// a full-length program per machine (including the bit register's hold).
const specs=JSON.parse(readFileSync(new URL("../../docs/packets.json",import.meta.url)));
const packetRuns=spawnSync(process.env.PYTHON??"python3",["-c",[
  "import dataclasses, json, sys",
  "from research.general.packets import relay",
  "for name,m in relay.machines().items():",
  "    longest = (list(m.commands)*int(sys.argv[1]))[:int(sys.argv[1])]",
  "    for outputs, ops in [*m.programs().items(), (None, longest)]:",
  "        for i in range(len(m.states)):",
  "            seed = dataclasses.asdict(m.seed(i, ops))",
  "            print(json.dumps([name, outputs, ops, i, seed, list(m.replay(i, ops))]))"
].join("\n"),String(maxOps)],{encoding:"utf8"});
assert.equal(packetRuns.status,0,packetRuns.stderr);
const counts={};
let longestTrit=0;
for(const line of packetRuns.stdout.trim().split("\n")) {
  const [name,outputs,ops,i,seed,events]=JSON.parse(line);
  const spec=specs[name], sim=packet(spec,i,ops);
  assert.deepEqual(sim.seed,seed);
  assert.deepEqual(sim.events,events);
  assert.deepEqual(sim.checkpoints,events.map(e=>e.tick));
  for(const e of events)assert.equal(sim.read(e.tick,e.site,e.raw.length),e.raw);
  if(!outputs)continue;
  assert.equal(sim.events.at(-1).state,outputs[i]);
  if(i===0){
    counts[name]=(counts[name]??0)+1;
    if(name==="trit"){
      assert.deepEqual(compileTrit(spec,outputs),ops);
      longestTrit=Math.max(longestTrit,ops.length);
    }
  }
}
assert.deepEqual(counts,{nand:4,bit:4,cycle:24,trit:27});
assert.equal(longestTrit,5);
assert.throws(()=>compileTrit(specs.trit,[0,1,3]));
assert.throws(()=>packet(specs.bit,2,[]));
assert.throws(()=>packet(specs.bit,0,["__proto__"]));
assert.throws(()=>packet(specs.cycle,0,Array(maxOps+1).fill("inc")));
// A bad table must disagree with the physical orbit, never drive the simulation.
const corrupted=structuredClone(specs.bit);
corrupted.commands.flip[1]=[0,1];
assert.throws(()=>packet(corrupted,0,["flip"]),/Register check failed/);
console.log("Packet seeds and checkpoints match Python on all four machines, including all 27 trit maps");

// Build the physical row independently in execution order. Each new packet
// goes to the left of all prior packets. The reference evolves one byte per
// cell, independently of the packed 32-cell runner used in the player.
const tile="00001000111000", padding=tile+"111111";
for(const bits of ["0","1","1101","0101101001110101"]) {
  const memory=wake(specs.bit,bits);
  const gates=[...wakeHistory(memory.archive)];
  assert.deepEqual(gates,memory.events.map(e=>e.gates).reverse());
  assert.equal(gates.reverse().slice(1).map(row=>row[10]).join(""),bits);
  for(const [k,e] of memory.events.entries()){
    assert.equal(e.visible,1);
    assert.equal(e.history,("00000"+bits.slice(0,k)).slice(-5));
    const pair=parseInt(e.history.slice(-2),2);
    assert.deepEqual(e.gates,Array.from({length:16},(_,f)=>(f>>pair)&1));
  }
  if(bits!=="1101")continue;
  for(let k=0;k<bits.length;k++)for(const mode of ["nand","right"]){
    const normal=wakeProbe(memory,mode,k),changed=wakeProbe(memory,mode,k,true);
    assert.equal(normal.preserved,specs.bit.states[1]);
    assert.equal(changed.preserved,specs.bit.states[1]);
    assert.equal(normal.result^changed.result,+bits[k]);
    for(const p of [normal,changed]){
      assert.equal(p.result,mode==="nand"?1-(p.input & +bits[k]):p.input | (1-Number(bits[k])));
    }
  }
}
assert.throws(()=>wake(specs.bit,"10x1"));
for(const [word,parity,nand,tick] of [["AAA",0,1,672],["AAB",0,1,672],["NAA",1,1,660],["NAB",1,0,660]]){
  const s=weighted(specs.trit,word,{mode:"phase",state:1,right:"10100"});
  assert.deepEqual(s.report,{parity,nand,tick});
  assert.equal(s.polls.findIndex(r=>r.marker),tick/12);
  const physical=evolve(s.seed,tick,0,tick+10);
  assert.equal(physical.read(tick,tick,2),String(nand)+parity);
  for(const sample of s.polls)assert.equal(sample.raw,physical.read(sample.tick,sample.tick,10));
}

const weightedCodes={
  A:specs.trit.commands.swap01[0],B:specs.trit.commands.swap12[0],M:specs.trit.commands.merge[0],
  P:"BBAABBBABABBABABAAA",N:"BBBBABABBAAABBBAAAA",
};
const weightedActs={A:"102",B:"021",M:"121",P:"021",N:"102"};
function checkWeighted(word,mode,state=1,right="0") {
  const probe=mode==="probes", raw=mode==="packets", m=word.length;
  const ops=raw?word:word.replace(/[+.-]/g,c=>({"+":"BP","-":"NA",".":"AA"})[c]);
  const start=probe?228*m:118*ops.length;
  const end=probe?1332*m:228*ops.length;
  let data=specs.trit.states[state];
  function append(commands) {
    for(const op of commands)data=weightedCodes[op].replace(/[AB]/g,c=>c==="A"?tile:padding)+data;
  }
  append(ops);
  if(probe){
    data=padding.repeat(2*m)+data;
    append(word.replace(/[+.-]/g,c=>({"+":"NA","-":"BP",".":"AA"})[c]).repeat(2));
  }
  const seed={data,start:start+16-data.length,left:[...padding].reverse().join(""),right};
  const s=weighted(specs.trit,word,{mode,state,right});
  assert.deepEqual(s.seed,seed);
  assert.equal(s.end,end);
  assert.deepEqual(s.checkpoints,s.events.map(e=>e.tick));
  const base=probe?-456*m:0, radius=20*(probe?m:ops.length);
  const reference=evolve(seed,end,base-radius-100,base+radius+100);
  for(let t=0;t<=end;t++) {
    const x=Math.floor(s.center(t))-32;
    assert.equal(s.read(t,x,65),reference.read(t,x,65));
  }
  for(const e of s.events){
    assert.equal(e.raw,reference.read(e.tick,e.site,16));
    assert.equal(e.raw,specs.trit.states[e.state]);
  }
  let tick=0, site=start, h=0, q=state;
  for(const [i,op] of [...ops].entries()){
    const delta=op==="P"&&q===2?1:op==="N"&&q===1?-1:0;
    const duration=216+12*delta;
    h+=delta;
    q=+weightedActs[op][q];
    tick+=duration;
    site+=duration-326;
    const e=s.events[i+1];
    assert.deepEqual([e.op,e.state,e.tick,e.site,e.balance],[op,q,tick,site,h]);
  }
  assert.equal(s.balance,h);
  if(!raw){
    assert.equal(q,1);
    assert.equal(h,word.split("+").length-word.split("-").length);
  }
  if(!probe){
    const bits=specs.trit.states[q];
    assert.equal(reference.read(end,20*h,16),bits);
    assert.deepEqual(s.decoded,{state:q,site:20*h,raw:bits,balance:h});
  }else{
    // Neither probe depends on the balance. The uncontrolled bit in an
    // unequal run is read directly from the reference, never assumed zero.
    const samples=[[444*m,14],[1332*m,14-456*m]].map(([tick,site])=>
      ({tick,site,bit:reference.cell(tick,site),raw:reference.read(tick,site-14,16)}));
    assert.deepEqual(s.probes,samples);
    assert.equal(reference.read(444*m,20*h,16),specs.trit.states[1]);
    assert.equal(reference.read(end,base-20*h,16),specs.trit.states[1]);
    if(h)assert.equal(samples[h>0?0:1].bit,1);
    assert.equal(samples.every(p=>p.bit===0),h===0);
    assert.equal(s.accepted,h===0);
  }
}
for(const op of "ABMPN")for(let q=0;q<3;q++)checkWeighted(op,"packets",q);
checkWeighted("MBPNAP","packets",0,"10110");
for(const word of ["+","-",".","++-","--+","+.-"]){
  checkWeighted(word,"counter");
  checkWeighted(word,"probes",1,"11001");
}
assert.throws(()=>weighted(specs.trit,"+".repeat(MAX_SIGNS+1)));
assert.throws(()=>weighted(specs.trit,"+",{state:0}));
assert.throws(()=>weighted(specs.trit,"Q",{mode:"packets"}));
const badTrit=structuredClone(specs.trit);
badTrit.commands.swap12[1][2]=0;
assert.throws(()=>weighted(badTrit,"P",{mode:"packets",state:2}),/Unexpected trit/);
console.log("Weighted packets, signed displacements and both probes match bytewise Rule 30");

for (const mode of ["three","toffoli"]) for (let i=0;i<8;i++) {
  const bits=i.toString(2).padStart(3,"0");
  const sim=moving({mode,bits,right:"10100111",rounds:12});
  let [a,b,d]=[...bits].map(Number);
  for (const event of sim.events) {
    assert.equal(event.abd,[a,b,d].join(""));
    const at=sim.midpoints[event.k];
    if(at) {
      assert.equal(at.and,a&b);
      if(mode==="three")assert.equal(at.xor,a^b);
    }
    if(mode==="toffoli")d^=a&b;
    else [b,d]=[b^a^1,d^a^b];
  }
}
for (const word of ["","-",".","+-","+.","-.-","++--","+++-","----","...."]) {
  const s=weighted(specs.trit,word,{mode:"square",right:"00110"});
  const m=word.length, h=Array.from(word).reduce((n,x)=>n+(x==="+"?1:x==="-"?-1:0),0);
  assert.equal(s.end,216*m*(4*m+6)+12*m*m);
  assert.equal(s.cell(s.end,14),Number(h!==0));
  assert.equal(s.events.at(-1).site,20*h*h);
  assert.equal(s.accepted,h===0);
  assert.equal(s.read(s.end,20*h*h,16),specs.trit.states[1]);
}
console.log("Three-bit gates, half-adder taps and fixed-site square tests passed");

// Rebuild every command, the clock signal and the continuation independently.
import {clockRun} from "../../docs/clock-engine.mjs";
import {packedOrbit} from "../../docs/weighted-engine.mjs";
const clockSpec={trit:specs.trit,
  latch:JSON.parse(readFileSync(new URL("../../docs/phase-latch.json",import.meta.url))),
  four:JSON.parse(readFileSync(new URL("../../docs/clock4.json",import.meta.url)))};
const clockSamples=[];
for(const [mode,word,future] of [["zero","+-","BP"],["zero","++","BP"],["zero","-+","AMPNB"],
    ["zero","+..",""],["square","-.","BP"],["square","+-","N"],["countdown","++",""]]){
  const s=clockRun(clockSpec,{mode,word,future});
  const samples=s.events.slice(2).map(e=>[e.tick,e.site,e.raw]);
  clockSamples.push({mode,word,future,seed:s.seed,samples});
  const total=[...word].reduce((a,c)=>a+(c==="+"?1:c==="-"?-1:0),0);
  assert.equal(s.test.value,Number(total!==0));
  for(const e of s.events)assert.equal(s.read(e.tick,e.site,e.raw.length),e.raw);
}
const countTest=spawnSync(process.env.PYTHON??"python3",["-c",[
  "import json, sys, dataclasses",
  "from research.general.zero import zero_test",
  "for item in json.load(sys.stdin):",
  "    w,m=item['word'], item['mode']",
  "    seed=zero_test.unary(w) if m=='countdown' else zero_test.encode(w,item['future'],m=='square')[0]",
  "    assert dataclasses.asdict(seed)==item['seed'],(w,m)",
  "    data=item['samples']",
  "    obs=list(zero_test.observe(seed,[(t,j,len(v)) for t,j,v in data]))",
  "    assert obs==[v for t,j,v in data]",
].join("\n")],{input:JSON.stringify(clockSamples),encoding:"utf8"});
assert.equal(countTest.status,0,countTest.stderr);
assert.throws(()=>clockRun(clockSpec,{mode:"zero",word:"-"}));
assert.throws(()=>clockRun(clockSpec,{mode:"four",word:"A"}));
assert.throws(()=>clockRun(clockSpec,{mode:"latch",word:"89"}));
for(let c=0;c<7;c++)for(const state of [0,1]){
  const s=clockRun(clockSpec,{mode:"latch",word:String(c),state});
  const delta=[[0,0],[1,1],[0,1],[1,0],[0,2],[2,0],[-4,-4]][c][state];
  assert.equal(s.events[2].tick,768+12*delta);
  assert.equal(s.events[2].value,state^(delta&1));
  assert.equal(s.end,1032);
  assert.equal(s.events.at(-1).site,20*delta);
}
for(const state of [0,1,2,3])for(const word of ["2","1C","0 1C 2 3C"]){
  const s=clockRun(clockSpec,{mode:"four",word,state});
  const first=s.events.find(e=>e.id==="R");
  assert.equal(first.value,Number((state+Number(word[0]))%4===2));
}
for(const flip of [false,true]){
  const loop=clockRun(clockSpec,{mode:"loop",flip});
  for(const k of [1,2])assert.equal(loop.cell(780+3072*k,-354-1448*k),Number(flip));
  for(const state of [0,1]){
    const m=clockRun(clockSpec,{mode:"memory",state,flip});
    for(const i of [0,1,2,3]){
      assert.equal(m.cell(1776*i+912,-810*i-262),state^Number(flip&&i>0));
    }
  }
}
const editSeed=clockRun(clockSpec,{mode:"four",word:"2C"}).seed;
const edits=new Map([[0,24],[31,-58],[33,12]]);
const slow=evolve(editSeed,123,-111,111,edits);
const fastClock=packedOrbit(editSeed,123,-111,111,edits);
for(const t of [123,0,1,2,32,33,90,31,32,123,121,12]){
  assert.equal(fastClock.read(t,-111,223),slow.read(t,-111,223));
}
console.log("Clock inputs, all seven timed gates, both memory switches and follow-on programs passed");

// Compare the physical input and every marked cell for all 16 longer experiments.
import {programRun,programs,lookupAddress} from "../../docs/program-engine.mjs";
const traces=[];
const samples=s=>s.events.map(e=>e.value).join(",");
function trace(mode, word, state){
  const run=programRun(specs,{mode,word,state});
  for (const e of run.events.toReversed()) {
    assert.equal(run.read(e.tick,e.site,e.raw.length),e.raw);
    assert.equal(run.events[run.index(e.tick)],e);
  }
  traces.push({mode,word:run.word,state:run.state,seed:run.seed,samples:run.events.map(e=>[e.tick,e.site,e.raw])});
  return run;
}
assert.equal(Object.keys(programs).length,16);
const repeat=trace("branch");
assert.deepEqual(repeat.checkpoints,[0,6180,12360,18540,24720]);
assert.equal(samples(repeat),"0,1,1,0,0");
assert.equal(samples(trace("branch","SCX",1)),"1,1,0,1,1,0,1");
assert.equal(samples(trace("choose","+.")),"0,1,0");
assert.equal(samples(trace("choose","..")),"0,0,1");
for(const [w,z] of [["+--",0],["+-+",1],["-..",0]]){
  const prod=trace("product",w);
  assert.equal(prod.seed.data.length,444645);
  assert.equal(prod.end,294564);
  assert.equal(prod.cell(prod.end,0),z);
}
const adder=trace("add","++",7);
assert.equal(samples(adder),"7,7,0,1");
assert.deepEqual(adder.events.slice(1).map(e=>e.flag),[1,1,0]);
assert.equal(samples(trace("add","-..+",6)),"6,6");
assert.equal(samples(trace("router")),"000,001,000,101,100");
for(let st=0;st<8;st++){
  trace("router","110101001011000",st);
  for (const w of ["00","01","10","11"]){
    const edits=trace("pulses",w,st);
    const target=(st>>>2)^Number((st&3)===0&&w[0]!==w[1]);
    assert.equal(+edits.events.at(-1).value,target);
  }
}
for (const word of ["00","01","10","11"]){
  const selector=trace("selector",word);
  assert.equal(+selector.events.at(-1).value,Number(word==="01"));
  const chain=trace("chain",word);
  assert.equal(chain.end,word==="01"?313:297);
  for (const mode of ["selector","chain"]) {
    const s=programRun(specs,{mode,word,flip:true});
    assert.equal(+s.events.at(-1).value,Number(word!=="01"));
  }
}
assert.deepEqual(lookupAddress(0x6996),{column:4915,phase:10});
for(const [table,input] of [["6996",7],["E880",1],["FFFE",0],["8000",15]]){
  const q=trace("lookup",table,input);
  for (const e of q.events.slice(1))assert.equal(+e.value,(parseInt(table,16)>>>input)&1);
}
assert.equal(samples(trace("paired")),"00,10,01,11,00");
assert.equal(samples(trace("single")),"00,01,00,01,00");
for(const mode of ["paired","single"])for(const state of [1,9,16,31]){
  const q=trace(mode,"FC",state);
  assert.equal(q.events.at(-1).raw,q.seed.data);
}
const digits=trace("digits","16");
assert.deepEqual(digits.distances,[0,1,3,5,7]);
for(let i=1;i<=16;i++)assert.equal(digits.events[i].digit,Math.log2(i&-i));
assert.equal(trace("forward").cell(624,-288),1);
assert.equal(programRun(specs,{mode:"forward",flip:true}).cell(624,-288),0);
trace("forward","F0012181",0);
assert.equal(samples(trace("toffoli")),"0011,1011,0011,1011,1011");
assert.equal(samples(trace("toffoli","E3")),"0011,0011,0011,0011,1011");
for(const [cmd,map] of [["A","41320"],["B","30412"],["C","10432"]]){
  for(let state=0;state<5;state++)assert.equal(trace("five",cmd,state).events.at(-1).label,"State "+map[state]);
}
for(let state=0;state<4;state++){
  const s=trace("tiles","E",state);
  for(const e of s.events.slice(1))for(let j=0;j<16;j++)assert.equal(+e.all[j],(j>>>state)&1);
}
for(const [mode,word] of [["branch","A"],["digits","17"],["toffoli","B9"],["single","-2"],["add","-."],["tiles","10"],["forward","7F"],["lookup","xxEE"]])
  assert.throws(()=>programRun(specs,{mode,word}));
const replayPrograms=spawnSync(process.env.PYTHON??"python3",["tests/site/program_reference.py"],
  {input:JSON.stringify(traces),encoding:"utf8",maxBuffer:1<<23});
assert.equal(replayPrograms.status,0,replayPrograms.stderr);
console.log("All 16 additional experiments agree with independent encoders and native evolution on "+traces.length+" rows");

import {storageRun, actionPhases} from "../../docs/storage-engine.mjs";
const memories=[];
function replayStorage(params) {
  const sim=storageRun(null,params);
  for (const e of sim.events.slice().reverse())assert.equal(sim.read(e.tick,e.site,e.raw.length),e.raw);
  const {mode,word,state,seed,flip,edit}=sim;
  memories.push({mode,word,state,seed,flip,edit,samples:sim.events.map(e=>[e.tick,e.site,e.raw]).concat(sim.minus?.records??[]).sort((a,b)=>a[0]-b[0])});
  return sim;
}
// One initial row per input. Compare all marked windows, including the
// diagnostic taps sampled just before the one-cell interventions.
{
  const orbit=(mode,word)=>replayStorage({mode,word});
  for(const [word,t] of [["010",273],["011",null],["010/W",295],["010/P",2319],["010/R",570],["010/E",570]]){
    const {send}=orbit("drain",word);
    assert.equal(send.caught,t);
    assert.equal(send.start,t===null?-1:t+29);
    if(word==="010")assert.deepEqual(send.attempts,[227,273]);
  }
  for(const [word,t] of [["1",702],["0",null],["1/X",2110],["EARLY",31]])
    assert.equal(orbit("miss2",word).send.caught,t);
  for(const word of ["1","0","1/X","1/Y","1/Z","1/W","1/A","1/P"])
    assert.equal(orbit("flaglink",word).send.start,word==="1"?21479:-1);
  for(const [word,hits] of [["00",[966,7515]],["01",[1235]],["10",[4787]],["11",[]],
    ["00/A",[4572]],["00/B",[966]],["01/A",[]],["10/B",[]]])
    assert.deepEqual(orbit("dyad",word).send.hits,hits);
  for(const [word,alarm] of [["D/101",172970],["D/110",86961],["E/101",952],["E/101/X",172970],
    ["D/100",-1],["X/101",-1],["E/111",952]])
    assert.equal(orbit("repeater",word).send.start,alarm);
  for(const bits of ["00","01","10","11"]){
    const word="00"+bits,[a,b]=[...bits].map(Number),r=1-a*b;
    const data=orbit("nandpair",word).send.turns;
    assert.equal(data[1].bits,"0"+bits+r);
    assert.equal(data[2].bits,bits+r+(1-b*r));
  }
  for(const word of ["0110","1110"]){
    const data=orbit("bitqueue",word).send.turns;
    assert.equal(data[4].bits,[...word].map(c=>1-c).join(""));
    assert.equal(data[8].bits,word);
  }
  for(const [mode,word] of [["drain","0100"],["miss2","0/X"],["flaglink","0/P"],
    ["dyad","10/A"],["repeater","D/101/X"],["bitqueue","100"],["nandpair","11001"]])
    assert.throws(()=>storageRun(null,{mode,word}));
}
{
  const input="1001110100110101",expected="1011011101111111",next="1111110111000001";
  const result=a=>a.map(v=>v.value).join("");
  for(let k=0;k<8;k++){
    const word=k.toString(2).padStart(3,"0"),run=replayStorage({mode:"strip110",word});
    let v=word;
    for(const [i,e] of run.events.entries()){
      assert.deepEqual([e.tick,e.site,e.value],[6*i,-4*i,v]);
      v=[0,1,2].map(j=>String((110>>parseInt(("0"+v+"0").slice(j,j+3),2))&1)).join("");
    }
  }
  for(const word of ["001/A","001/B"]){
    const s=replayStorage({mode:"strip110",word});
    assert.deepEqual(s.events.slice(0,5).map(e=>e.value),["001","011","111","111","101"]);
  }
  for(const word of ["10","011/A","001/C"])assert.throws(()=>storageRun(null,{mode:"strip110",word}));
  for(let k=0;k<16;k++){
    const word=k.toString(2).padStart(4,"0");
    const run=replayStorage({mode:"ring110",word});
    let v=word;
    for(const [i,e] of run.events.entries()){
      assert.deepEqual([e.tick,e.site,e.value],[5*i,-3*i,v]);
      const wrap=v.at(-1)+v+v[0];
      v=[0,1,2,3].map(j=>String((110>>parseInt(wrap.slice(j,j+3),2))&1)).join("");
    }
    const edited=replayStorage({mode:"ring110",word:word+"/B"});
    assert.deepEqual(edited.events.slice(0,3).map(e=>e.raw),run.events.slice(0,3).map(e=>e.raw));
    if(!k)assert.deepEqual(edited.events.slice(3,6).map(e=>e.value),["0111","1101","0111"]);
  }
  for(const [word,marks] of [["000000000000",[]],["000001000000",[90]],["100000000000",[]],["1".repeat(24),[18,72,126,180,234,288,342,396]]]){
    const s=replayStorage({mode:"pulse110",word});
    assert.deepEqual(s.ruleWave.marks,marks);
  }
  for(const start of ["111","001","010","000"])for(const change of ["","/1","/2"]){
    const s=replayStorage({mode:"bell110",word:start+change});
    if(start==="111"&&!change){
      assert.deepEqual(s.ruleWave.marks,[17,173]);
      assert.deepEqual(s.events.filter(e=>[17,56].includes(e.tick)).map(e=>e.raw),["000000001","000000000"]);
      assert.deepEqual(s.events.filter(e=>[39,78].includes(e.tick)).map(e=>e.value),["001","010"]);
    }
    if(start==="111"&&change==="/1")assert.deepEqual(s.ruleWave.marks,[134,290]);
    if(start==="111"&&change==="/2")assert.deepEqual(s.ruleWave.marks,[17,56,212]);
  }
  for(const [mode,word] of [["bell110","101"],["pulse110","0".repeat(25)],["ring110","0011/A"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const mode of ["scan110","fold110","twice110","fold2"]){
    const twin=["twice110","fold2"].includes(mode);
    for(const word of [input,"1011/W","1/W","0","00101","100",input+input]){
      const s=replayStorage({mode,word}).ruleScan;
      if(word===input||word==="1011/W"){
        assert.equal(result(s.first),word===input?expected:"1110");
        if(twin)assert.equal(result(s.second),word===input?next:"1011");
      }
      if(twin)for(const [i,a] of s.first.entries()){
        assert.equal(a.t+7,s.second[i].t);
        assert.equal(a.x,s.second[i].x);
      }
      if(mode==="fold2")assert.deepEqual(s.samples.slice(0,2).map(a=>[a.t,a.x]),[[50,-28],[57,-28]]);
    }
  }
  const x=replayStorage({mode:"twice110",word:"00101/X"}).ruleScan;
  assert.equal(x.second[2].value,"1");
  for(const word of ["0111","0111/X","0011","1010"]){
    const s=replayStorage({mode:"atlas110",word}).ruleScan;
    if(word.startsWith("0111"))assert.equal(s.joint,word.endsWith("X")?"00":"10");
  }
  for(const [mode,word] of [["fold2","100/XX"],["scan110","11/X"],["twice110","111/X"],
    ["atlas110","101"],["fold110",input+input+"1"]])assert.throws(()=>storageRun(null,{mode,word}));
}
{
  const live=replayStorage({mode:"fourtag",word:"10"}).tagStation;
  const empty=replayStorage({mode:"fourtag",word:"00"}).tagStation;
  const delayed=replayStorage({mode:"fourtag",word:"10/X"}).tagStation;
  assert.deepEqual(live.turns.map(v=>v.tape),["10","0110","110","10","0110","110"]);
  assert.deepEqual(empty.turns.map(v=>v.tape),["00","0","","","",""]);
  assert.deepEqual(live.matches,[]);
  assert.deepEqual(empty.matches,[76027,145564,215101,284638]);
  assert.deepEqual(delayed.matches,[284638]);
  for(let i=0;i<live.trace.length;i++)
    assert.equal(live.trace[i]!==empty.trace[i],i>=76353&&(i-76353)%69537===0);
  for(const word of ["0100","1100","0100/C","0100/X","0000","0010","0001","1000","1001","1010"]){
    const {fourStation:s}=replayStorage({mode:"station4",word});
    assert.equal(s.visits[0].write,+s.visits[4].bits[0]);
    if(word==="0100")assert.deepEqual(s.visits.map(v=>v.bits),["0100","1001","0010","0100","1001"]);
    if(word.includes("/")||word==="1100")assert.equal(s.matches[0],140039);
  }
  for(const [mode,cases] of [
    ["taglink",{"001":null,"011":null,"101":null,"111":1698,"111/2":3375,"111/4":6729,
      "111/A":null,"111/B":null,"111/D":1711}],
    ["rivet",{"mute":null,"loud":649,"loud/X":701,"111000":25,"000000":null,"111001":25,"001000":25}],
    ["poll",{"000":null,"100":null,"010":null,"001":null,"110":217,"011":217,"101":217,
      "111":217,"000011":1894,"100011":null,"000000011100":3571}]
  ])for(const [word,alarm] of Object.entries(cases)){
    const f=replayStorage({mode,word}).field;
    assert.equal(f.alarm,alarm,mode+" "+word);
  }
  for(const [mode,word] of [["rivet","null"],["poll","11"],["fourtag","1"],["station4","1111"],["taglink","101/A"]])
    assert.throws(()=>storageRun(null,{mode,word}));
}

for(const state of [0,1])for(const flip of [false,true]){
  for(const word of ["1/0","01/1","010/2","0110/0","11111/2","00100/4"]){
    const s=replayStorage({mode:"store",word,state,flip});
    assert.deepEqual(s.comparisonRows.map(({normal,edited})=>normal[0]^edited[0]),
      [...word.split("/")[0]].map((_,i)=>+(i===+word.at(-1))));
  }
  for(const word of ["0","2","3","4"]){
    const s=replayStorage({mode:"reread",state,word,flip});
    assert.equal(s.events.at(-2).raw[2],s.events[1].raw[2]);
  }
}
for(const word of ["00","01","10","11"]){
  for(const flip of [false,true]){
    const s=replayStorage({mode:"bank",word,flip}),[u,v]=[...word].map(Number);
    const b=u^v^Number(flip);
    assert.equal(s.events[2].value,""+((1-u)&v)+(u&(1-v)&b));
    assert.equal(s.nextVisit,[72,108,36][parseInt(s.events[2].value,2)]);
  }
  const s=replayStorage({mode:"seven",word});
  for(const e of s.events.slice(2))assert.equal(+e.value,+(word==="11"));
}
for(let z=-4;z<=4;z++){
  const s=replayStorage({mode:"signed",word:String(z)});
  assert.deepEqual(s.events.map(e=>+e.value),Array.from({length:9},(_,i)=>z+i));
}
assert.equal(new Set(actionPhases()).size,8192);
assert.equal(Math.max(...actionPhases()),64604);
for(const state of [0,5,15]){
  const s=replayStorage({mode:"actions",state});
  assert.deepEqual(s.checkpoints,[0,70148,135518,211960,271666]);
  assert.equal(parseInt(s.events.at(-1).value,2),state^((state&4)<<1));
}
for(const [mode,word] of [["store","11/2"],["signed","-5"],["reread","9"],["bank","4"],["seven","010"],["actions","2000"]])
  assert.throws(()=>storageRun(null,{mode,word}));
import {memory,editable} from "../../docs/memory-engine.mjs";
import {memoryLesson,memoryTitles} from "../../docs/memory-notes.mjs";
assert.deepEqual(Object.keys(memoryTitles).sort(),Object.keys(memory).sort());
for(const mode of Object.keys(memory)){
  const s=replayStorage({mode});
  assert.ok(memoryLesson(s).includes("Math and Lean proofs"));
  for(let i=1;i<s.events.length;i++)assert(s.events[i].tick>s.events[i-1].tick,mode);
  if(editable.has(mode)){
    if(mode==="qendless"){assert.equal(s.edit,undefined);assert.deepEqual(s.signal.hits,[]);continue;}
    const copy=replayStorage({mode,flip:true});
    assert.deepEqual(copy.seed,s.seed);
    assert.deepEqual(copy.events.filter(e=>e.tick<=s.edit[0]).map(e=>e.raw),
      s.events.filter(e=>e.tick<=s.edit[0]).map(e=>e.raw));
    if(mode==="qfork"){
      // This counterexample demonstrates a bypass even after a real edit.
      assert.deepEqual(copy.events.map(e=>e.raw),s.events.map(e=>e.raw));
      assert.equal(copy.signal.arrival,1036192);
    }else assert.notEqual(s.events[s.index(s.comparison)].value,copy.events[copy.index(s.comparison)].value,mode);
  }
}
for(const state of [0,13,28,45,63])for(const word of ["50","38"]){
  const a=replayStorage({mode:"banks",word,state}),b=replayStorage({mode:"banks",word,state,flip:true});
  assert.equal(a.writes[0].next,a.writes[1].y);
  assert.notEqual(a.writes[1].y,b.writes[1].y);
  assert.equal(parseInt(a.writes[1].raw.slice(2),2)^parseInt(b.writes[1].raw.slice(2),2),3);
}
for(let i=0;i<16;i++){
  const s=replayStorage({mode:"address",word:i.toString(16).toUpperCase(),state:(i*23)%64});
  assert.equal(s.writes[1].selected,s.writes[0].selected^s.toggle);
  const q=replayStorage({mode:"sequence",state:i});
  assert.equal(new Set(q.events.map(e=>e.value)).size,16);
  assert.equal(q.events[0].value,q.events.at(-1).value);
}
for(const state of [0,1,2,3]){
  for(const flip of [false,true]){
    replayStorage({mode:"tape",state,word:"11/11",flip});
    replayStorage({mode:"tape",state,word:"10/00/10/11/00/11/10/01",flip});
    replayStorage({mode:"flow",word:state.toString(2).padStart(2,"0"),flip});
    replayStorage({mode:"send",word:state.toString(2).padStart(2,"0"),flip});
  }
  for(const word of ["0","011","FFF","F35"])replayStorage({mode:"coupled",word,state:state*5});
}
for(const word of ["1","2"]) {
  for(const mode of ["nor","choice","relay"])replayStorage({mode,word,flip:true});
  replayStorage({mode:"scale",word});
}
for(const word of ["A","ABA","MMABAB"])for(const state of [0,1,2]){
  const s=replayStorage({mode:"alarm",word,state});
  const end=[...word].reduce((t,op)=>({A:[1,0,2],B:[0,2,1],M:[1,2,1]})[op][t],state);
  assert.equal(s.final,end);
  assert.equal(s.hits.length,end===1?5:0);
}
for(const [a,b] of [["0","0"],["1","1"],["011","101"],["10","01"],["111","111"]]){
  const both=[...a].map((v,i)=>v&b[i]);
  const k=both.indexOf(1),count=both.reduce((n,v)=>n+v,0);
  const data="101010".slice(0,a.length);
  for(const mode of ["match","collision"]){
    const s=replayStorage({mode,word:(mode==="match"?data+"/":"")+a+"/"+b});
    assert.equal(s.answer,k<0?null:k);
    if(k>=0&&mode==="match")assert.equal(s.events.at(-2).value,data[k]);
  }
  const s=replayStorage({mode:"dot",word:data+"0/"+a+"/"+b});
  assert.equal(s.answer,count);
  assert.equal(s.events.at(-2).value,(data+"0")[count]);
}
for(const [mode,word] of [["banks","1"],["address","10"],["tape","11/01/2"],["dot","00/11/11"],
  ["flow","1"],["alarm","X"],["match","01/10/1"],["collision","/"],["sequence","2"],
  ["coupled","1000"],["archive","01"],["scale","3"],["relay","0"],["nor","3"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// Recheck every gate, all five-bit compact banks and all three controls.
for(let g=0;g<16;g++)for(let state=0;state<4;state++){
  const word=g.toString(16).toUpperCase(),result=(g>>((state>>1)+2*(state&1)))&1;
  for(const flip of [false,true]){
    const s=replayStorage({mode:"edge",word,state,flip});
    assert(s.blocks.every(([_,x,c,b],i)=>+c===1-b&&+b===(result^(flip&&i>1))));
  }
}
for(const [word,last] of [["1023","33222123203121321221211212012133122"],["0",null],["00",null],["310230000120",null]]){
  const s=replayStorage({mode:"grow",word});
  if(last)assert.equal(s.scans[7],last);
  for(const [n,line] of s.scans.entries())for(const [i,d] of [...line].entries()){
    assert.equal(parseInt(s.read(n+i,n-i-1,2),2),+d);
    if(n>0)assert(line.endsWith("3122"));
  }
}
for(let i=0;i<32;i++)for(const flip of [true,false]){
  const word=i.toString(2).padStart(5,"0");
  const s=replayStorage({mode:"retain",word,flip});
  for(const k of [0,1,2]){
    const w=s.events[s.index(512*k+338)],r=s.events[s.index(512*(k+1))];
    assert.equal(r.value,w.value[0]+(w.value[1]^(flip&&!k))+w.value[2]);
  }
}
for(let i=0;i<8;i++)for(const flip of [true,false]){
  const s=replayStorage({mode:"fuse",word:i.toString(2).padStart(3,"0"),flip});
  const [t,a,b]=s.events[2].value;
  assert.equal(+s.events[4].value,t^((a^flip)&b));
}
for(const word of ["1","0"])for(const flip of [true,false]){
  const s=replayStorage({mode:"marker",word,flip});
  assert.deepEqual(s.hits,flip?[13500]:[]);
}
for(const state of [0,1])for(const word of ["0","1"]){
  const s=replayStorage({mode:"trip",word,state});
  assert.deepEqual(s.hits,state?[0,1,2,3].map(i=>3910+1860*word+17*i):[]);
  const w=replayStorage({mode:"wave",word:word+"1",state});
  const d=replayStorage({mode:"wave",word:word+"1",state,flip:true});
  for(const t of [65,73])assert.equal(+(w.events[w.index(t)].value[1]!==d.events[d.index(t)].value[1]),+(t===65+state*8));
}
for(let state=0;state<4;state++)for(const word of ["00","01","10","11"]){
  const s=replayStorage({mode:"capture",word,state});
  assert.equal(!!s.hits.length,s.events.slice(0,3).some(e=>e.value===word));
}
for(const word of ["++","--","+-","-+"])replayStorage({mode:"balance",word});
for(const word of ["1/0/10/01","1/1/10/01","0/1/10/11","101/010/11/0011001100"]){
  const s=replayStorage({mode:"tables",word});
  assert.equal(!!s.report,word[0]==="1");
}
for(const state of [0,1,2,3])replayStorage({mode:"dual",state,word:"000/111"});
for(const word of ["1","10_1"])replayStorage({mode:"append",word});
for(const [mode,word] of [["grow","-1"],["edge","10"],["append","1|"],["dual","1"],["twice","0"],
  ["capture","110"],["wave","11/11"],["fuse","xy"],["balance","+-+"],["marker","2"],["trip","-1"],
  ["retain","0102"],["rotor","111101"],["dispatch","11/0"],["sweeps","01/10/1"],["tables","1/1/00/1"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// The stop time is determined by the first pair match, even when the
// physical seed extends the word during the computation.
for(const [word,flip,first,locked] of [
  ["71A09",false,240,null],["71A09",true,null,140],["882A2",false,null,72],
  ["88AA2",false,108,null],["52",false,null,0],["4",false,4,null]
]){
  const s=replayStorage({mode:"watch",word,flip});
  assert.equal(s.first,first);
  assert.equal(s.locked,locked);
  assert.equal(Array.from({length:s.end+1},(_,i)=>s.read(i,0,2)).indexOf("01"),first??-1);
}
{
  const ticks=[0,32,76,128,180,232,284,336,388,440,492,536,580];
  let raw=0xf4ab6c27b06eee27n;
  for(let d=1;d<=14;d++){
    raw=50n+128n*raw;
    const s=replayStorage({mode:"watch",word:(raw>>1n).toString(16)});
    assert.deepEqual([s.first,s.stalled,s.end],[ticks[d]??null,d>=13?604:null,ticks[d]??604]);
    assert.equal(Array.from({length:s.end+1},(_,i)=>s.read(i,0,2)).indexOf("01"),ticks[d]??-1);
  }
  assert.equal(replayStorage({mode:"watch",word:"882A2"}).stalled,68);
  const edited=replayStorage({mode:"watch",word:"52",flip:true});
  assert.deepEqual([edited.stalled,edited.locked],[32,32]);
  assert.throws(()=>storageRun(null,{mode:"watch",word:"1".repeat(65)}));
}
for(let op=0;op<16;op++)for(let state=0;state<4;state++){
  const s=replayStorage({mode:"watchgate",word:op.toString(16),state});
  const result=(op>>((state>>1)+2*(state&1)))&1;
  assert.equal(s.first,result?52:null);
  if(!result)assert(s.locked!==null&&s.locked<=20);
}
for(const state of [0,1]){
  const s=replayStorage({mode:"sensor",state});
  assert.equal(s.visits.map(e=>e.q).join(""),state?"00000000000000111111":"01100000010101111100");
  assert.equal(s.hits[0],state?5228:379);
  for(const word of ["1","0132","33","10012011"]){
    for(const flip of [false,true]){
      const z=replayStorage({mode:"boundary",state,word,flip});
      for(const [i,e] of z.edges.entries())if(i){
        const prev=z.edges[i-1];
        assert.equal(e.reg,(prev.d>>(prev.reg^(flip&&i===1)))&1);
        if(i>=2)assert.equal(e.j-prev.j,228+4*(prev.reg-e.reg));
      }
    }
  }
}
for(let v=0;v<16;v++){
  const word=v.toString(2).padStart(4,"0");
  const s=replayStorage({mode:"fork",word});
  assert.equal(s.events[1].value,String(+(v!==15)));
  for(let state=0;state<4;state++)for(const flip of [false,true]){
    const u=replayStorage({mode:"echo",word,state,flip});
    const bit=+(state!==3)^flip;
    assert.equal(u.routes[0].next,word.slice(2*bit,2*bit+2));
  }
}
for(let state=0;state<4;state++)for(const flip of [false,true]){
  replayStorage({mode:"couple",state,word:"111/000/101/010/011",flip});
  const s=replayStorage({mode:"echo",state,word:"0011/0111/1011/1100/0011/0111/1011/1100",flip});
  if(!flip&&state===0)assert.equal(new Set(s.routes.map(e=>e.pair)).size,4);
}
for(const flip of [false,true]){
  const s=replayStorage({mode:"fresh",word:"8",flip});
  assert.equal(s.rounds.map(r=>r.changed).join(""),flip?"YTYTYTYT":"TYTYTYTY");
}
for(const [mode,word] of [["watch","G"],["watchgate","A0"],["sensor","12"],["fork","100"],
  ["couple","01"],["echo","001"],["fresh","0"],["boundary","4"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// Verify the low-level samples independently for every new circuit.
// Exhaust the small truth tables as well as changing each address bit.
import {controllerModes} from "../../docs/controller-engine.mjs";
{
  for(const word of ["0","1"]){
    const s=replayStorage({mode:"stopcell",word}),b=Number(word);
    assert.deepEqual(s.stopcell,{first:b?null:485,history:b?"101101000101":"101101001110",decision:1-b});
    assert.deepEqual(s.checkpoints,[0,253,264,474,475,485]);
    assert.equal(s.events[1].raw,b?"0111110":"1100101");
    const trace=Array.from({length:s.end+1},(_,t)=>s.cell(t,0));
    const matches=trace.flatMap((bit,t)=>bit&&trace[t+1]===0&&trace[t+11]===0?[t+11]:[]);
    assert.deepEqual(matches,b?[]:[485]);
    memories.at(-1).samples=trace.map((v,t)=>[t,0,String(v)]).concat(memories.at(-1).samples).sort((a,b)=>a[0]-b[0]);
  }
  assert.throws(()=>storageRun(null,{mode:"stopcell",word:"10"}));
  for(const [word,launch,heard,bit] of [["-",33,513,1],["0000",74913,75265,1],
      ["1000",74977,75265,1],["0110",79521,79873,0]]){
    const s=replayStorage({mode:"siren",word});
    assert.deepEqual(s.siren,{launch,heard,bit});
    assert.deepEqual(s.checkpoints,launch===33?[0,33,481,513]:[0,33,launch,heard-32,heard]);
    assert.equal(s.events[1].value,"0");
    assert.equal(s.events.at(-1).raw,bit+"0".repeat(22)+"1");
    for(let t=launch+32;t<=heard;t+=32){
      const strip=s.read(t,t-25,24);
      assert.equal(strip.slice(1)==="0".repeat(22)+"1",t===heard);
      memories.at(-1).samples.push([t,t-25,strip]);
    }
    memories.at(-1).samples.sort((a,b)=>a[0]-b[0]);
  }
  assert.throws(()=>storageRun(null,{mode:"siren",word:"11"}));
  const [a,b,c]=["1","0","-"].map(word=>replayStorage({mode:"bell",word}));
  assert.deepEqual(a.checkpoints,[0,1,64,65,800,1671968,1671969]);
  assert.deepEqual(a.events.map(e=>e.value),["101","0","100","1","11","100","1"]);
  assert.deepEqual(b.bell,{pop:96,launch:96});
  assert.deepEqual(c.bell,{pop:null,launch:null});
  assert.deepEqual([b.events.at(-1).value,c.events.at(-1).value],["0","1"]);
  assert.throws(()=>storageRun(null,{mode:"bell",word:"01"}));
  assert.throws(()=>storageRun(null,{mode:"qcontact",word:"-"}));
  for(const flip of [false,true]){
    const gate=replayStorage({mode:"qlane",word:"10",flip}).signal;
    assert.equal(gate.launch,flip?null:63834);
    assert.equal(gate.field,flip?0xa8c800:0xa23800);
    for(const word of ["10","001"]){
      const s=replayStorage({mode:"qseed",word,flip}).signal;
      assert.equal(s.first,flip?null:7168-s.raw);
      assert.equal(s.qualified,s.first);
    }
    for(const n of [0,4,99]){
      const a=replayStorage({mode:"qspan",word:n+"/11",flip});
      assert.equal(a.signal.first,7597+26*n+(flip?2112:0));
    }
    for(const word of ["4/1","0/0","99/0","1/1"]){
      const r=replayStorage({mode:"rdrum",word,flip});
      assert.equal(r.signal.first,word.endsWith("1")||flip?91*r.signal.n+182:null);
    }
    for(const word of ["1/2","0/0","0/11"]){
      const q=replayStorage({mode:"rlive",word,flip});
      const [b,k]=word.split("/").map(Number);
      let bits=String(b);
      for(let i=0;i<12;i++)bits+=i===k&&flip?1:1-Number(bits.at(-1));
      assert.equal(q.signal.states,bits);
    }
  }
  for(const [word,mode,c,end] of [["1","hit",25,30977],["0","dead",36,129281]]){
    const s=replayStorage({mode:"qreader",word});
    assert.equal(s.end,end);assert.equal(s.readerAt(end).mode,mode);
    assert.equal(s.readerAt(end).c,c);
    assert.equal(s.readerAt(2305).c,word==="1"?196608:131072);
  }
  for(const word of ["01","10"]){
    const s=replayStorage({mode:"qalias",word});
    assert.equal(s.signal.accepts,word==="01");assert.equal(s.events.at(-1).value,"001");
    assert.equal(s.end,word==="01"?180224:409600);
  }
  for(const [mode,cases] of [
    ["qfour",[["-",null],["0",null],["1",307],["00",null],["01",1616,null],["01/1",1616,null],
      ["01/2",1616,null],["10",648],["11",890,1616],["000",null],["001",307,null],
      ["010",null],["011",912,912],["011/1",912,null],["100",362],["101",494],["110",307],["111",307]]],
    ["qbinary",[["-",null],["0000",null],["0001",1319,null],["0001/1",1319,null],["0100",1110,null],
      ["0100/1",1110,null],["0101",1055,1055],["00000",null],["00001",604,null],["00010",null],
      ["00011",417,417],["01000",null],["01001",582,582],["01010",null],["01011",1462,1462]]]
  ])for(const [word,t,f] of cases){
    const s=replayStorage({mode,word});
    assert.equal(s.signal.column.first,t);
    assert.equal(s.signal.path.at(-1).mark,t!==null);
    assert.equal(s.seed.data.length,mode==="qfour"?90:101);
    if(f!==undefined){
      const b=replayStorage({mode,word,flip:true});
      assert.equal(b.signal.first,f);
      assert.equal(b.comparison,t);
      assert.deepEqual(b.seed,s.seed);
      assert.equal(b.signal.path.at(-1).tick,b.edit[0]);
    }else assert.equal(s.canFlip,false);
  }
  for(const [mode,word] of [["qfour","0010"],["qbinary","010"],["qbinary","1010"],["qfour","1/1"],["qbinary","0001/2"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,t] of [["-",null],["0",null],["1",648],["00",null],["01",395],
      ["10",null],["11",901],["1/1",648],["11/1",901]]){
    const a=replayStorage({mode:"qtrigger",word});
    assert.equal(a.signal.column.first,t);
    assert.equal(a.signal.path.at(-1).mark,t!==null);
    assert.equal(a.seed.data.length,95);
    if(a.edit){
      const b=replayStorage({mode:"qtrigger",word,flip:true});
      assert.equal(b.signal.first,word==="11/1"?901:null);
    }
  }
  for(const [word,t,f] of [["LATE",1385,null],["LIVE",null,1385],["LIVE/0",null,43],
      ["LIVE/122",null,1385],["LIVE/1200",null,13243]]){
    const a=replayStorage({mode:"qfree",word}),b=replayStorage({mode:"qfree",word,flip:true});
    assert.equal(a.signal.first,t);
    assert.equal(b.signal.first,f);
    assert.deepEqual(a.seed,b.seed);
    assert.equal(a.signal.port.reads[a.edit[0]/11].v^2,b.signal.port.reads.at(a.edit[0]/11).operand);
  }
  for(const word of ["0","1","01011","1".repeat(40)])replayStorage({mode:"qfree",word});
  const flags=Array.from({length:16},(_,j)=>j.toString(2).padStart(4,"0"));
  for(const word of [...flags,"ZERO","RULE","H1","H2"]){
    const a=replayStorage({mode:"qflag",word}),v=a.signal.receiver.flag;
    assert.equal(v.before,word==="ZERO"?"1011":"0110");
    assert.equal(a.signal.first,word==="0110"?1169:null);
    assert.equal(v.lock===null,word==="0110");
    assert.equal(a.read(1169,-3,4),word==="0110"?"0010":"0011");
    if(flags.includes(word)){
      const bits=[...a.read(170,194,9)].map(Number);
      [7,6,4,1].forEach((index,j)=>bits[index]=Number(word[j]));
      for(let i=1;i<8;i++)
        assert.equal(a.cell(171,194+i),bits[i-1]^(bits[i]|bits[i+1]));
    }
  }
  for(const word of ["000","01100","abcd"])assert.throws(()=>storageRun(null,{mode:"qflag",word}));
  for(const base of [...Array.from({length:13},(_,i)=>String(i+1)),"BUILD"])for(const suffix of ["","/0"]){
    const s=replayStorage({mode:"qreturn",word:base+suffix}),build=base==="BUILD";
    const n=build?141:+base,launch=build?1296:1168,loss=launch+129*n+1;
    assert.equal(s.signal.first,suffix?null:loss);
    assert.equal(s.read(loss,-3,4),suffix?"0011":"0010");
    if(build)assert.equal(s.read(0,5700,82),"0".repeat(82));
    if(suffix)continue;
    if(build)assert.deepEqual(s.signal.receiver.route.lengths.filter((_,t)=>t%32===0),[4810,5056,5302,5548,5797]);
    for(let i=0;i<=n;i++)assert.equal(s.read(launch+129*i,41*(n-i)+1,16),"1101101101010000");
  }
  for(const word of ["0","14","1/1","BUILD0","/0"])assert.throws(()=>storageRun(null,{mode:"qreturn",word}));
  for(const word of ["-","0","1","00","01","10","11","10110","1011".repeat(8)]){
    const s=replayStorage({mode:"reel",word}),bits=word.replace("-","");
    assert.deepEqual(s.reel.reads.map(v=>v.first),[...bits,"End","·","·"]);
    assert.deepEqual(s.reel.reads.map(v=>v.second),["·",...bits,"End","·"]);
    for(let t=0;t<=s.end;t++)assert.equal(s.read(t,1,7)==="1101000",t%442===0);
  }
  for(const word of ["01-","1112","0".repeat(33)])assert.throws(()=>storageRun(null,{mode:"reel",word}));
  for(const word of ["01","11","01/X","11/X","01/C","00","10"]){
    const {meter:m}=replayStorage({mode:"scanmeter",word});
    const flip=word.endsWith("/X"),halt=(word[0]==="0")!==flip&&!word.endsWith("/C");
    assert.equal(m.raw,+word[0]);
    assert.equal(m.pending,(word[0]==="1"?"11":"")+(word[1]==="1"?"00":""));
    assert.equal(m.read.join(""),m.pending);
    assert.equal(m.remote,halt?458661:null);
    assert.equal(m.empty,halt?458633:null);
  }
  for(const mode of ["thirteen","meter"])for(const word of ["0","1","1/1","0/S0","0/P7","0/S97","0/P300"]){
    const s=replayStorage({mode,word}),m=s.meter;
    const t=word[1]==="/"&&"SP".includes(word[2])?(m.fast?13:26)*Number(word.slice(3)):
      m.fast?(word.length===1?2860:4537):(word.length===1?4654:8008);
    assert.equal(m.trigger,t);
    assert.equal(m.alarm,word==="0"?null:t+(m.fast?20:73));
    assert.equal(m.remote,word==="0"?null:t+(m.fast?61:73));
    for(const r of m.turns)assert.equal(s.read(r.t,-26,32),s.traceWords[r.t].toString(2).padStart(32,"0").split("").reverse().join(""));
  }
  assert.equal(replayStorage({mode:"meter",word:"1/C"}).meter.alarm,null);
  for(let i=0;i<8;i++){
    const bits=i.toString(2).padStart(3,"0"),send=[3,5,6,7].includes(i);
    for(const suffix of send?["","/N","/C"]:["","/N"]){
      const {meter:m}=replayStorage({mode:"meter",word:bits+suffix});
      assert.equal(m.alarm,send&&suffix!=="/C"?125:null);
    }
  }
  for(let i=0;i<16;i++){
    const word=i.toString(2).padStart(4,"0");
    const {cadence:c}=replayStorage({mode:"plane",word});
    assert.equal(c.report,i&5?null:120);
    assert.equal(c.turns[0].queue,word);
    if(!(i&5))assert.equal(replayStorage({mode:"plane",word:word+"/X"}).cadence.turns[4].queue,"01");
  }
  for(const b of [0,1])for(const edit of ["","/X"]){
    const value=b^Number(!!edit);
    const {recall85:r}=replayStorage({mode:"recall85",word:b+edit});
    assert.equal(r.alarm,value?null:1725);
    const {recall85:q}=replayStorage({mode:"recall85",word:b+"/0000111"+edit});
    assert.equal(q.alarm,value?1859:null);
    assert.deepEqual(q.records.map(x=>x.out).filter(Boolean),value?["11"]:Array(4).fill("0001"));
  }
  for(const [mode,word] of [["meter","0/C"],["thirteen","111"],["meter","0/S301"],["recall85","0/2"],
    ["scanmeter","111"],["scanmeter","10/C"],["plane","001"],["plane","1100/X"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,result,safe] of [["1/XHH/100","000",true],["1/HHH/110","110",false],
      ["0/01X/010","010",true],["1/XHHX01XHH/100100100","000101000",true]]){
    const {vote:v}=replayStorage({mode:"vote",word});
    assert.equal(v.observed,result);
    assert.equal(v.protectedRun,safe);
    assert.equal(v.expected===result,safe);
  }
  for(let k=0;k<8;k++)for(const suffix of ["","/0","/1"]){
    const word=k.toString(2).padStart(3,"0")+suffix;
    const {tripwire:r}=replayStorage({mode:"exchange",word});
    const early=suffix?suffix==="/1":k%4===0;
    assert.equal(r.report,early?846:890);
    assert.equal(r.empty,early?825:869);
  }
  let reports=0;
  for(let k=1;k<64;k++){
    const word=k.toString(2).slice(1)||"-";
    const {cadence:c}=replayStorage({mode:"cadence",word});
    assert.equal(c.turns[0].queue,word.replace("-",""));
    if(c.report!==null)reports++;
    if(word.length===4)assert.equal(c.report,word[1]+word[3]==="00"?120:null);
  }
  assert.equal(reports,49);
  for(const [word,value] of [["0000/X","01"],["1001/X","0101"],["1111/X","01"]]){
    const {cadence:c}=replayStorage({mode:"cadence",word});
    assert.equal(c.turns[4].queue,value);assert.equal(c.report,null);
  }
  for(const [mode,word] of [["vote","1/LXH"],["vote","0/HHH/0"],["exchange","0"],["cadence","0100/X"],["cadence","010101"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(let j=0;j<8;j++)for(const [tail,n] of [["",2],["/0",0],["/6/N",6]]){
    const bits=j.toString(2).padStart(3,"0"),word=bits+tail;
    const {repetition:r}=replayStorage({mode:"repetition",word});
    const on=bits.split("1").length>=3;
    assert.equal(r.first,on?131+129*n:-1);
    assert.equal(r.times.length,on?n+1:0);
    assert.equal(r.trace[r.beat],on?"0":"1");
  }
  for(const [word,arrivals,report] of [["00",[],142],["10",[44],186],["01",[88],186],["11",[44,88],230]]){
    const {pairfeed:r}=replayStorage({mode:"pairfeed",word});
    assert.deepEqual(r.arrivals,arrivals);
    assert.equal(r.report,report);
    assert.equal(r.empty,report-32);
    assert.equal(r.turns[4].queue,["0","001","001","00101"][parseInt(word,2)]);
  }
  for(const [mode,word] of [["repetition","00"],["repetition","111/33"],["pairfeed","000"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,dates] of [["-",[]],["01010",[1699,2243]],["010100",[]],["011",[1155,1369]],["1",[281]]]){
    const {forge}=replayStorage({mode:"forge",word});
    assert.deepEqual(forge.reports.map(r=>r.t),dates);
    if(word==="01010")assert.deepEqual(forge.stored,["","01","","01",""]);
    if(word==="010100")assert.deepEqual(forge.valid,[1971,2515]);
    if(word==="011")assert.deepEqual(forge.reports.map(r=>r.step),[4,2]);
  }
  for(let i=0;i<8;i++)for(const opt of ["","/0","/1"]){
    const word=i.toString(2).padStart(3,"0")+opt;
    const {tripwire:s}=replayStorage({mode:"tripwire",word});
    const early=opt?opt==="/1":i===4;
    assert.equal(s.report,early?978:1066);
    assert.equal(s.rewrite,early?924:1012);
    assert.deepEqual(s.turns.slice(-4).map(r=>r.q),["1","10","0",""]);
  }
  for(const [word,seq] of [["10","10 00 00"],["10/1","10 01 10"],["10/2","10 00 01"],["00","00 01 10"],["01","01 11 11"],["11","11 10 01"]]){
    const {wheel}=replayStorage({mode:"wheel",word});
    assert.equal(wheel.turns.map(r=>r.pair).join(" "),seq);
    assert.deepEqual(wheel.hits,word==="00"?[177622]:word==="10"||word==="10/2"?[384372]:[]);
  }
  {
    const a=replayStorage({mode:"holly",word:"101"}),b=replayStorage({mode:"holly",word:"111"});
    const changed=[];
    for(let t=0;t<=a.end;t++)if(a.trace[t]!==b.trace[t])changed.push(t);
    assert.deepEqual(changed,[210058,279595,349132]);
    assert.deepEqual(a.holly.hits,[209732,279269,348806]);
    assert.deepEqual(b.holly.hits,[]);
    assert.equal(a.seed.start,b.seed.start);
    const delta=[];
    for(let i=0;i<a.seed.data.length;i++)if(a.seed.data[i]!==b.seed.data[i])delta.push(i+a.seed.start);
    assert.deepEqual(delta,[73]);
    for(const word of ["-","1","01","11","001","011"]){
      const {holly:s}=replayStorage({mode:"holly",word});
      assert.equal(s.hits.length,({"-":6,"1":5,"001":3})[word]??0);
    }
  }
  for(const [mode,word] of [["holly","10"],["forge","0112"],["wheel","10/3"],["tripwire","11"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,alarm] of [["-",21],["0",32],["1",32],["00",43],["10",43],["01",null],["11",null]]){
    const s=replayStorage({mode:"loopback",word});
    assert.equal(s.loopback.alarm,alarm);
    if(alarm!==null)continue;
    assert.deepEqual(s.loopback.turns.slice(1,5).map(r=>r.tape),["1","11","1","11"]);
    for(const pin of [22,23,24])for(const lap of [0,5,99]){
      const a=replayStorage({mode:"loopback",word:word+"/"+pin+"/"+lap});
      assert.equal(a.loopback.alarm,22*lap+(pin===23?65:43));
      assert.equal(a.loopback.empty,a.loopback.alarm-21);
    }
  }
  for(const word of ["01/21","01/22/111","10/22","2","111"])assert.throws(()=>storageRun(null,{mode:"loopback",word}));
  for(const [alarm,inputs] of [[21,["-"]],[32,["0","1"]],[43,["00","10"]],[null,["01","11"]],
      [54,["000","001","100","101"]],[76,["010","011","110","111"]]]){
    for(const word of inputs){
      const {loopback:s}=replayStorage({mode:"triplet",word});
      assert.equal(s.alarm,alarm);
      if(alarm===76)assert.deepEqual(s.turns.map(r=>r.tape),[word,word.slice(1),word[2]+"01","01","1",""]);
      if(alarm===null)assert.deepEqual(s.turns.slice(1,5).map(r=>r.tape),["1","01","1","01"]);
    }
  }
  for(const word of ["000/22","001/22","010/23","110/23","011/11","011/24","111/11","111/24"]){
    const {loopback:s}=replayStorage({mode:"triplet",word});
    assert.equal(s.alarm,54);
    assert.ok(s.turns.every(r=>!r.append));
    assert.equal(s.turns[2].tape,String(+word[2]^Number(word.endsWith("/22"))));
  }
  for(const word of ["0000","001/24","01/22","010/11","2"])assert.throws(()=>storageRun(null,{mode:"triplet",word}));
  assert.deepEqual(replayStorage({mode:"triplet",word:"LIMIT"}).events.map(e=>e.value),
    ["00","00","00","00","00","00","11"]);
  for(const [mode,answers] of Object.entries({
    qduo:{"0":207,"1":714,"01":null,"11":null},
    qneedle:{"-":null,"0":null,"1":null,"00":null,"01":311,"10":1065,"11":493},
  })){
    for(const [word,result] of Object.entries(answers)){
      const a=replayStorage({mode,word});
      assert.equal(a.signal.first,result);
      const {log,opts}=a.signal.receiver.direct;
      if(mode==="qneedle"&&word==="10")
        assert.deepEqual(log.map(e=>[e.w,e.t,e.site]),[["10",0,44],["001",82,124],["01",94,135],["1",118,155]]);
      for(const [i,[t,x]] of opts.entries()){
        const b=replayStorage({mode,word:word+"/"+i,flip:true});
        assert.deepEqual(b.edit,[t,x]);
        assert.equal(b.signal.first,mode==="qneedle"&&word==="1"?649:mode==="qduo"&&word==="0"&&i?207:null);
      }
    }
    for(const word of ["111","01/8","1/0/0"])assert.throws(()=>replayStorage({mode,word}));
  }
  for(const k of [0,1,4,5,132,133,134,1500,2048]){
    const a=replayStorage({mode:"qport",word:String(k)});
    assert.equal(a.seed.data.length,25+13*k);
    assert.equal(a.signal.first,25+13*k);
    assert.equal(a.signal.receiver.reads.length,k+1);
  }
  for(const m of [0,2,15]){
    const quiet=replayStorage({mode:"qport",word:m+"/0"});
    const send=replayStorage({mode:"qport",word:m+"/1"});
    assert.equal(quiet.signal.first,null);
    assert.equal(send.signal.first,77+1677*m);
    const diff=Array.from(quiet.seed.data,(b,i)=>b===send.seed.data[i]?0:i+1).filter(Boolean);
    assert.deepEqual(diff,[533*m+19]);
  }
  for(const word of ["2/0/117","2/1/117"]){
    const a=replayStorage({mode:"qport",word,flip:true});
    assert.deepEqual(a.edit,[1538,4]);
    assert.equal(a.signal.first,1546);
  }
  for(const word of ["2049","16/1","0/1/4","1/2","abc"])assert.throws(()=>replayStorage({mode:"qport",word}));
  const trunk=replayStorage({mode:"qchord",word:"67/66"});
  for(const misses of [0,1,2,367,500,1005,1006]){
    const s=replayStorage({mode:"qchord",word:String(misses)}),radius=11*misses+5;
    assert.deepEqual(s.signal.span,{misses,start:11*(1006-misses),width:radius});
    assert.equal(s.signal.lead.first,radius);
    assert.equal(s.signal.lead.word,"11100");
    assert.equal(s.signal.lead.forecast,radius+27);
    assert.equal(s.signal.first,radius+27);
    assert.equal(s.signal.port.reads.length,misses+1);
    assert.equal(s.read(0,21,radius),trunk.read(11*(1006-misses),21,radius));
  }
  assert.throws(()=>replayStorage({mode:"qchord",word:"1007"}),/1006/);
  assert.equal(replayStorage({mode:"qfree",word:"LIVE/0",flip:true}).signal.lead.word,"01101");
  for(const n of [63,67]){
    const a=replayStorage({mode:"qchord",word:n+"/-"});
    assert.equal(a.signal.first,null);
    for(const i of [0,17,n-1]){
      const b=replayStorage({mode:"qchord",word:n+"/"+i});
      assert.equal(b.signal.first,a.signal.board.dates[i]);
      assert.equal([...a.seed.data].filter((c,k)=>c!==b.seed.data[k]).length,1);
    }
  }
  for(const word of ["00","01","10","11"])for(const flip of [false,true]){
    const s=replayStorage({mode:"qpocket",word,flip}),fires=(word[1]==="0")!==flip;
    const date=word[0]==="0"?4274:69592;
    assert.equal(s.signal.column.first,fires?date:null);
    assert.equal(s.signal.first,fires?date+1:null);
    assert.equal(s.signal.triple,fires?date-1:null);
    assert.deepEqual(s.signal.quartet.slice(0,2),fires?[date+5,date+7]:[]);
    assert.equal(s.signal.chorus.breaks[0]??null,fires?date:null);
    if(fires){
      assert.equal(s.signal.chorus.joined.slice(date-4,date+1).join(""),"10100");
      assert(s.signal.chorus.breaks.some(t=>t>=date+5));
    }
    if(fires)assert.equal(s.events.find(e=>e.id==="Four").value,"1111");
    assert.equal(s.seed.data.length,word[0]==="0"?1838:29153);
    assert.equal(s.signal.column.bits[date],Number(!fires));
    assert.equal(s.signal.pocket.log.at(-1).tape==="",word[1]==="0");
  }
  for(const [word,t,edited] of [["0",null,85],["1",85,null],["0110",1009,1031],["0001",1053,null],
      ["1111/2",987,987],["00000110",3143,3165],["0000111100001101",9171,9193]]){
    const s=replayStorage({mode:"qstop",word}),d=replayStorage({mode:"qstop",word,flip:true});
    assert.equal(s.signal.column.first,t);
    assert.equal(d.signal.column.first,edited);
    assert.equal(s.signal.reports.length,word.split("/")[0].split("1").length-1);
    const v=[...word.split("/")[0]];
    v[d.signal.selected]=1-v[d.signal.selected];
    const twin=storageRun(null,{mode:"qstop",word:v.join("")});
    assert.deepEqual(twin.signal.column.bits,d.signal.column.bits);
    assert.equal(twin.read(d.end,0,48),d.read(d.end,0,48));
  }
  assert.throws(()=>storageRun(null,{mode:"qpocket",word:"010"}));
  for(const word of ["1/1","010","1102","10000000/8"])
    assert.throws(()=>storageRun(null,{mode:"qstop",word}));
  for(const [mode,word,expected] of [["qpanel","10",325],["qpanel","0011",null],["qpanel","-",null],
      ["qpanel","0101",39],["qcut","01110",4615],["qcut","01111",null],["qgrove","0001",26923],
      ["qgrove","01",8047],["qgrove","0",null]]){
    const s=replayStorage({mode,word});
    assert.equal(s.signal.column.first,expected);
    if(expected!==null)assert.equal(s.signal.first,expected+1);
    const altered=replayStorage({mode,word,flip:true});
    assert.equal(altered.signal.column.first,expected===null?altered.edit[0]+15:null);
  }
  assert.equal(replayStorage({mode:"qpanel",word:"10/0",flip:true}).signal.column.first,39);
  assert.deepEqual(replayStorage({mode:"qpanel",word:"10"}).signal.column.broken,{tick:325,old:1,bit:0});
  assert.equal(replayStorage({mode:"qpanel",word:"0011"}).signal.column.broken,null);
  for(const flip of [false,true]){
    const one=replayStorage({mode:"qislands",word:"11001100",flip});
    assert.deepEqual(one.signal.hits,[flip?3677:2717]);
    assert.deepEqual(one.signal.frames.map(f=>f.bit),flip?[0,1]:[1,0]);
    const pairs=replayStorage({mode:"qmatch",word:"111/101",flip});
    assert.deepEqual(pairs.signal.hits,flip?[15197]:[18077,20957]);
    assert.deepEqual(pairs.signal.trials.map(f=>f.j),[914,929,949]);
  }
  assert.deepEqual(replayStorage({mode:"qmatch",word:"11/11/0"}).signal.hits,[]);
  assert.deepEqual(replayStorage({mode:"qislands",word:"-"}).signal.frames,[]);
  for(const word of ["0","1","1/0","1/1","1/2"]){
    const sim=replayStorage({mode:"qspruce",word,flip:word.includes("/")});
    assert.deepEqual(sim.signal.hits,word==="1"?[6255]:[]);
    assert.equal(sim.signal.second,Number(word==="1"||word==="1/2"));
  }
  assert.throws(()=>storageRun(null,{mode:"qmatch",word:"1/101"}));
  assert.throws(()=>storageRun(null,{mode:"qspruce",word:"1/3"}));
  for(const [word,hits,flipHits] of [["00",[]],["10",[221],[]],["01",[2936],[]],
      ["01/2",[2936],[]],["11/1",[221,2936],[2936]],["11/2",[221,2936],[221]],["11/3",[221,2936],[221]]]){
    assert.deepEqual(replayStorage({mode:"qduet",word}).signal.hits,hits);
    if(flipHits)assert.deepEqual(replayStorage({mode:"qduet",word,flip:true}).signal.hits,flipHits);
  }
  for(const [word,t] of [["G/00",null],["G/10",null],["G/01",3733],["G/11",3929],["G/01/2",3733],
      ["G/11/2",3929],["R/00",null],["R/10",457],["R/01",3733],["R/11",639],["R/01/2",3733]]){
    const r=replayStorage({mode:"qmast",word});
    assert.equal(r.signal.first,t);
    if(t!==null){
      assert.deepEqual(r.signal.hits.slice(0,4),[t,t+14,t+28,t+42]);
      assert.equal(replayStorage({mode:"qmast",word,flip:true}).signal.hot,0);
    }
  }
  for(const [word,t,v,u] of [["-",null,null,null],["0",null,null,null],["00",null,null,null],
      ["1",3190,4312358,5394],["01",2779,4312345,12251],["10",27326,4312592,null],["11",5118,4312410,19825]]){
    for(const [mode,expected] of [["qrunway",t],["qcanopy",v],["qendless",u]]){
      const k=mode==="qcanopy"?"arrival":"first";
      assert.equal(replayStorage({mode,word}).signal[k],expected);
      if(expected!==null)assert.equal(replayStorage({mode,word,flip:true}).signal[k],null);
    }
  }
  for(const mode of ["qrunway","qcanopy","qendless"]){
    for(const word of mode==="qendless"?["1/1"]:["1/1","10/1","10/2","10/3","10/5"]){
      const r=replayStorage({mode,word,flip:true});
      assert.equal(r.signal[mode==="qcanopy"?"arrival":"first"],null);
      if(word==="10/2")assert.equal(r.events.find(e=>e.id==="Child").value,"0");
    }
  }
  for(const tape of ["10","11"])for(const bits of ["00","01","10","11"]){
    const s=replayStorage({mode:"qrestore",word:tape+"/"+bits}).signal;
    assert.equal(s.arrival,bits==="11"?4312345:bits==="00"?(tape==="10"?4312592:4312410):null);
  }
  for(const [word,arrival] of [["00",null],["01",1036049],["11",1036192],["10",1063869]]){
    assert.equal(replayStorage({mode:"qfork",word}).signal.arrival,arrival);
    if(arrival)assert.equal(replayStorage({mode:"qfork",word,flip:true}).signal.arrival,word==="11"?arrival:null);
  }
  for(const word of ["10/1","10/2","10/3"])assert.equal(replayStorage({mode:"qfork",word,flip:true}).signal.arrival,null);
  for(const [word,hits] of [["00",[42,1252]],["01",[]],["10",[1450]],["11",[]]])
    assert.deepEqual(replayStorage({mode:"racorn",word}).signal.hits,hits);
  assert.deepEqual(replayStorage({mode:"racorn",word:"00",flip:true}).signal.hits,[1296]);
  for(const [word,t] of [["X/0","01010101"],["I/1","11111111"],["0/1","10000000"],["1/0","01111111"]])
    assert.equal(replayStorage({mode:"bwell",word}).signal.probes,t);
  assert.equal(replayStorage({mode:"bwell",word:"X/0",flip:true}).signal.probes,"01101010");
  for(const [word,states,other] of [["1011/01/10","0","1"],["1/11/11","1","1"],
      ["010110/10/01/011010","0000","0110"],["0/11/01/010100","1101","1000"]]){
    assert.equal(replayStorage({mode:"bchain2",word}).signal.states,states);
    assert.equal(replayStorage({mode:"bchain2",word,flip:true}).signal.states,other);
  }
  for(const word of ["0","1"])
    assert.equal(replayStorage({mode:"rpair",word}).signal.phase,word==="1"?308:44);
  for(const [mode,word] of [["qrunway","00/2"],["qendless","10/1"],["qmast","Z/0"],["rpair","3"],
      ["qrestore","01/01"],["qduet","10/3"],["racorn","0"],["bchain2","0/01/00/1"],["qfork","01/3"],
      ["qcanopy","10/0"],["bwell","XX/0"]])assert.throws(()=>storageRun(null,{mode,word}));
  assert.equal(replayStorage({mode:"qlane",word:"00"}).signal.field,0xa3e800);
  assert.equal(replayStorage({mode:"qspan",word:"3/01"}).signal.first,null);
  for(const word of ["-","0","1","00","01","11","000"]){
    const s=replayStorage({mode:"qseed",word}).signal;
    if(word==="000"){
      assert.equal(s.first,1022);
      assert.equal(s.signature,1737451);
      assert.equal(s.qualified,null);
    }
  }
  for(let i=0;i<13;i++){
    const n=i?i:99;
    const a=replayStorage({mode:"qfront",word:i+"/"+n});
    assert.equal(a.signal.first,129*n+10-(i+12)%13);
  }
  for(const [word,states] of [["0X","001"],["I","00"],["IX1XI","001100"],["x0i","0100"]])
    assert.equal(replayStorage({mode:"btwist",word}).signal.states,states);
  for(const [word,yes] of [["101/2/4",false],["1/0/0",true],["11/2/2",true],["00/3/4",true],["0/0/0",false],["110/4/6",true]])
    assert.equal(replayStorage({mode:"btorch",word}).signal.first!==null,yes);
  for(const [mode,word] of [["qlane","11"],["qseed","101"],["qspan","1/00"],["qfront","13/1"],["rdrum","2/3"],["rlive","0/12"],["btwist","F"],["btorch","1/3/4"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,flip,hit] of [["2/00",false,null],["2/01",false,4503],["2/01",true,4580],
      ["0/10",false,194],["2/11",true,4503],["99/11",false,2779]]){
    assert.equal(replayStorage({mode:"qretry",word,flip}).signal.first,hit);
    const s=storageRun(null,{mode:"qretry",word,flip}).signal;
    assert.equal(s.tagFirst,(word==="2/01"&&flip)||s.track==="00"?null:s.track==="01"?790:0);
  }
  for(const [word,flip,states] of [["IX",false,"001"],["IX",true,"010"],["XI",true,"010"],["I1",true,"011"]]){
    assert.equal(replayStorage({mode:"btwist",word,flip}).signal.states,states);
  }
  assert.throws(()=>storageRun(null,{mode:"qretry",word:"4/001"}));
  for(const [word,flip] of [["00",false],["01",false],["10",false],["10",true],["11",false]]){
    const r=replayStorage({word,flip,mode:"qgrow"});
    assert.equal(r.signal.grows,word.endsWith("1"));
    assert.equal(r.signal.launch,word==="10"&&!flip?63834:null);
    assert.equal(r.signal.provedArrival,r.signal.launch?8297001:null);
  }
  assert.throws(()=>storageRun(null,{mode:"qgrow",word:"1"}));
  for(const flip of [false,true]){
    for(const [word,t] of [["1",610],["100",39346],["110",38914],["10000",2518450]]){
      const q=replayStorage({mode:"qecho",word,flip});
      assert.equal(q.signal.first,flip?null:t);
      assert.equal(q.signal.labels.at(-1)[1],word==="110"?4:3*word.length+1);
      assert.equal(q.signal.generated,word!=="110");
    }
    for(const word of ["00","01","10","11"]){
      const d=replayStorage({mode:"qdock",word,flip});
      assert.equal(d.signal.first,(word!=="00")!==flip?(word[0]==="1"?32770:33202):null);
    }
    for(const word of ["1/1","1/0","0/1","0/0"]){
      const d=replayStorage({mode:"qbeat",word,flip});
      assert.equal(d.signal.first,(word==="1/1")!==flip?24783:null);
      assert.equal(d.signal.visits,flip||word==="1/1"?689:992);
    }
    for(const word of ["0/0","0/4","0/99","1/3"]){
      const q=replayStorage({mode:"rrail",word,flip});
      assert.equal(q.signal.stored,word[0]==="1"||flip?"1":"0");
    }
    for(const word of ["24/000/0f","24/010/10","40/110/08","25/101/1f"]){
      const q=replayStorage({mode:"bquint",word,flip});
      const [n,s,g]=word.split("/");
      const i=s[2]==="1"||flip?4:+s[0]+2*s[1];
      assert.equal(q.signal.first,parseInt(g,16)>>i&1?70*n+62:null);
    }
  }
  for(const word of ["0/1","5/0001001","0/000","5/000001","40/1000","1/01"]){
    const q=replayStorage({mode:"qgap",word});
    const [n,bits]=word.split("/"),i=bits.slice(0,+n).indexOf("1");
    assert.equal(q.signal.first,i===-1?null:i);
  }
  for(let i=0;i<8;i++){
    const bits=i.toString(2).padStart(3,"0").split("").reverse().join("");
    for(const gate of [0,0xe8,0x69,255]){
      const n=6+i;
      const q=replayStorage({mode:"bocto",word:n+"/"+bits+"/"+gate.toString(16)});
      assert.equal(q.signal.choices,3*(n-5));
      assert.equal(q.signal.first,gate>>i&1?169+70*n:null);
      assert.equal(q.signal.triple,[23,210,180].map(g=>g>>i&1).join(""));
    }
  }
  for(const [mode,word] of [["qecho","00"],["qecho","100000"],["qdock","001"],["qbeat","1/01"],
    ["qgap","42/1"],["bocto","5/101/10"],["bquint","24/010/20"],["rrail","1/111"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const flip of [false,true]){
    for(const op of ["eq","ne","gt"])for(const [m,n] of [[0,0],[0,1],[2,0],[3,3],[1,4],[4,1]]){
      const s=replayStorage({mode:"qcompare",word:[op,m,n].join("/"),flip});
      const yes={eq:m===n,ne:m!==n,gt:m>n}[op];
      assert.equal(s.signal.first!==null,yes!==flip);
    }
    for(const bit of [0,1]){
      for(const n of [0,10]){
        const d=replayStorage({mode:"qdirect",word:n+"/1"+bit,flip});
        const c=replayStorage({mode:"qchild",word:n+"/"+bit,flip});
        assert.equal(d.signal.first,bit&&!flip?13856+129*n:null);
        assert.equal(c.signal.first,bit&&!flip?3378+129*n:null);
      }
      const u=replayStorage({mode:"qsync",word:"5000/"+bit,flip});
      assert.equal(u.signal.first,!!bit!==flip?6682:null);
    }
    const r=replayStorage({mode:"qswap",word:"1",flip});
    assert.equal(r.signal.first,flip?null:499);
    assert.equal(r.signal.empty,flip?146:114);
    assert.equal(r.signal.packet,flip?429:49);
    for(const [word,t] of [["0/0/1",1883],["1/0/1",5237],["1/0/0",5237],["2/3/4",20330],["2/3/2",20330]]){
      const s=replayStorage({mode:"qsplit",word,flip});
      assert.equal(s.signal.first,(word[2]<word[4])!==flip?t:null);
    }
    for(const [word,t] of [["1/0/1",60578],["1/0/0",60578],["1/1/2",80702]]){
      const s=replayStorage({mode:"qpace",word,flip});
      assert.equal(s.signal.command*13+11,t);
      assert.equal(s.signal.visits,1+(s.signal.command-15)/36);
      assert.equal(s.signal.first,(word[2]<word[4])!==flip?t:null);
    }
  }
  for(const word of ["0","-"])assert.equal(replayStorage({mode:"qswap",word}).signal.first,null);
  for(const [mode,word] of [["qcompare","lt/1/1"],["qcompare","eq/21/0"],["qsplit","1/2/1"],
    ["qpace","2/0/1"],["qdirect","0/01"],["qchild","11/1"],["qswap","00"],["qsync","6682/0"]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const a of [0,1])for(const b of [0,1]){
    const bits=""+a+b;
    const s=replayStorage({mode:"qsum",word:bits+"/ssss"});
    assert.equal(s.signal.sum,a^b);
    assert.equal(s.signal.carry,a&b);
    assert.equal(s.signal.first,(a&b)?21772:null);
    for(const c of [0,1]){
      const q=replayStorage({mode:"qthree",word:bits+c+"/ssssss"});
      assert.equal(q.signal.first,!a&&b&&!c?32643:null);
    }
    for(const flip of [true,false])for(const op of ["xor","xnor"]){
      const q=replayStorage({mode:"bselect",word:"0/"+op+"/"+bits,flip});
      assert.equal(q.signal.first,((a!==b)===(op==="xor"))!==flip?5954:null);
    }
    for(let gate=0;gate<16;gate++)for(const site of [2,17]){
      const flip=site===17||gate%2===1;
      const q=replayStorage({mode:"bpair",word:"1/"+gate+"/"+site+"/"+bits,flip});
      const index=(Number(!a||b)+2*Number(a===b))^(flip?(site===2?1:2):0);
      assert.equal(q.signal.index,index);
      assert.equal(q.signal.first,(gate>>index)&1?6026:null);
    }
  }
  for(const site of [12,17])for(const tape of ["1011010","0011","-"])for(const flip of [false,true]){
    const run=replayStorage({mode:"bglimpse",word:site+"/2/"+tape,flip});
    assert.equal(run.signal.first,(tape==="1011010")!==flip?598:null);
  }
  assert.equal(replayStorage({mode:"qsum",word:"10/scms"}).signal.first,21772);
  assert.equal(replayStorage({mode:"qsum",word:"11/ssss",flip:true}).signal.first,null);
  assert.equal(replayStorage({mode:"qthree",word:"010/ssssss",flip:true}).signal.first,null);
  for(const [mode,word] of [["bpair","0/16/2/01"],["bselect","1/or/11"],["bglimpse","17/2/01"],
    ["qsum","1/ssss"],["qthree","110/ssmm"]])assert.throws(()=>storageRun(null,{mode,word}));
  for(const k of [0,3,13,20])for(const w of ["000","001","100","101"]){
    const word=k+"/"+w;
    for(const flip of [false,true]){
      const s=replayStorage({mode:"qpriority",word,flip});
      const a=w[0]==="1",b=w[2]==="1";
      assert.equal(s.signal.first,a?297+129*k:b&&!flip?583+129*k:null);
      assert.equal(s.signal.pin,w[2]);
      if(!a){
        const c=replayStorage({mode:"qcommon",word,flip});
        assert.equal(c.signal.first,b!==flip?505+129*k:null);
        assert.equal(c.signal.pin,String(1-Number(w[2])));
      }
    }
  }
  for(const word of ["000","001","100","101"]){
    const s=replayStorage({mode:"qcopy",word});
    assert.equal(s.signal.first,word==="000"?null:word==="001"?55795:55509);
    if(word[0]==="1"){
      const d=replayStorage({mode:"qcopy",word,flip:true});
      assert.equal(d.signal.first,s.signal.first);
      assert.notEqual(d.events.at(-2).value,s.events.at(-2).value);
    }
  }
  for(const n of [0,1,3,20])for(const v of [0,1])for(const flip of [false,true]){
    const s=replayStorage({mode:"bdot",word:n+"/"+v,flip});
    const active=v===Number(flip);
    assert.equal(s.signal.first,active?1421+70*n:null);
    assert.equal(s.signal.vetoes,203+10*n-Number(active));
  }
  for(const n of [1,8,31]){
    const s=replayStorage({mode:"bedge",word:String(n)});
    assert.equal(s.signal.first,70*n);
    assert.equal(s.signal.vetoes,10*n-1);
  }
  for(const mode of ["bcollide","bcut"])for(const pair of ["00","01","10","11"]){
    for(const flip of [false,true]){
      const s=replayStorage({mode,word:"0/"+pair,flip});
      const a=Number(pair[0]),b=Number(pair[1])^Number(flip);
      assert.equal(s.signal.first,a?(b?(mode==="bcut"?null:3549):1771):(b?1911:null));
    }
  }
  for(const [mode,word] of [["qpriority","3/111"],["qcommon","1/100"],["qcopy","11"],
    ["bdot","7"],["bedge","0"],["bcut","3/111"],["bcollide","50/01"]])
    assert.throws(()=>storageRun(null,{mode,word}));

  for(const [word,arrivals] of [["0/1",[1142]],["3/1",[1142,1271,1400,1529]],["20/1",Array.from({length:21},(_,i)=>1142+129*i)],["3/0",[]],["3/-",[]]]){
    const s=replayStorage({mode:"qcanal",word});
    assert.deepEqual(s.signal.arrivals,arrivals);
    if(arrivals.length)assert.equal(replayStorage({mode:"qcanal",word,flip:true}).signal.first,null);
  }
  for(const [word,hits] of [["0",[1296]],["1",[976,1536]],["-",[]]]){
    const s=replayStorage({mode:"qrearm",word});
    assert.deepEqual(s.signal.hits,hits);
    for(const t of hits)assert.equal(s.read(t+4,1,9),s.read(0,1,9));
  }
  assert.deepEqual(replayStorage({mode:"qrearm",word:"1",flip:true}).signal.hits,[1276]);
  for(const [word,first,canChange] of [["-",null],["01",null],["11",128,128],["10",null,128],["100110101",1800,1800],["100010101",null,1800]]){
    const s=replayStorage({mode:"qnor",word});
    assert.equal(s.signal.first,first);
    assert.equal(s.signal.miss,word==="01");
    assert.deepEqual(s.signal.contacts,first?["11","11",...Array(6).fill("01"),"00"]:Array(9).fill("11"));
    if(canChange)assert.equal(replayStorage({mode:"qnor",word,flip:true}).signal.first,first?null:canChange);
  }
  for(const [word,mark,sign] of [["0/1",1,11],["2/101101001",28,4301],["2/101101101",null,null],["3/-",null,null],["3/10",4,297]]){
    const s=replayStorage({mode:"bgrow",word});
    assert.deepEqual([s.signal.mark,s.signal.sign,s.signal.first],[mark,sign,sign===null?null:sign+29]);
    if(word==="2/101101101")assert.deepEqual(s.signal.visits.at(-1),[67,8019,141]);
  }
  for(const [word,n,first] of [["-",0,null],["01",4,29784],["0000",4,null],["00000000001000",13,102000],["01000000001000",20,null]]){
    const s=replayStorage({mode:"sparse",word});
    assert.deepEqual([s.signal.data.length,s.signal.first],[n,first]);
    if(first!==null)assert.equal(s.events.at(-1).value,"0010101101010");
  }
  for(const [mode,word] of [["qcanal","21/1"],["qnor","100100000"],["qrearm","00"],["bgrow","5/1"],["sparse","1".repeat(56)]])
    assert.throws(()=>storageRun(null,{mode,word}));
  for(const [word,first,changed] of [["0/00",null],["2/00",null],["2/10",11250,9740],
      ["2/01",9110,16030],["2/11",14230,20800],["20/11",14410,20980]]){
    const s=replayStorage({mode:"qtwin",word});
    assert.equal(s.signal.first,first);
    if(first){
      assert.equal(s.events.at(-1).raw,"000101101");
      const d=replayStorage({mode:"qtwin",word,flip:true});
      assert.deepEqual([d.signal.first,d.signal.locked],[null,changed]);
    }
  }
  for(const [word,first,step] of [["11111",1184,13],["00111",1470,16],["01011",1756,19],
    ["01101",2042,22],["01110",2328,25],["01111",null,null],["00",612,7],["01",null,null]]){
    const s=replayStorage({mode:"brelay",word});
    assert.deepEqual([s.signal.first,s.signal.mark],[first,step]);
    const e=replayStorage({mode:"brelay",word,flip:true});
    assert.equal(e.signal.first,first?first+11:e.edit[0]+18);
    for(const t of s.signal.pins)assert.equal(s.cell(t-1,12),1);
  }
  for(const [word,first,mark] of [["1",1921,true],["0",1921,false],["-",1921,false],["1010",1052,true],
      ["0011",1052,false],["1011010",1679,true],["0011011",1679,false]])for(const flip of [false,true]){
    const s=replayStorage({mode:"qswitch",word,flip});
    assert.equal(s.signal.first,mark!==flip?first:null);
    assert.equal(s.signal.socket,mark!==flip?48:176);
  }
  for(const [word,first,lead] of [["0/1",201,201],["1/0",null,137],["5/6",886,886],
      ["6/6",null,959],["6/5",null,822],["9/9",null,1370]]){
    const s=replayStorage({mode:"shutter",word});
    assert.deepEqual(s.signal,{lead,first,temporal:first&&first+2,signature:first?"110":"111"});
  }
  for(const [word,first] of [["101/11 1111/0000",17601],["101/11 1111/1111",null],
    ["0/1",3201],["1/1",null],["/",null],["/ 0/1",5001]]){
    const s=replayStorage({mode:"batch",word});
    assert.equal(s.signal.first,first);
    if(first)assert.equal(s.cell(first-1,2),1);
    assert(s.events.every((e,i)=>!i||e.tick>s.events[i-1].tick));
  }
  for(const mode of ["qtwin","brelay","qswitch","shutter","batch"])
    assert.throws(()=>storageRun(null,{mode,word:"110?"}));
  for(const word of ["1","10"])for(const flip of [false,true]){
    const s=replayStorage({mode:"bstation",word,flip});
    assert.deepEqual(s.signal.pulses,Array.from({length:15},(_,i)=>6+26*i));
    assert.equal(s.end,word==="1"?(flip?2830:3740):(flip?3110:3880));
    assert.equal(s.events.at(-1).value,(word==="1")!==flip?"01":"00");
    assert.equal(s.events.find(e=>e.tick===396).value,word==="1"?"011":"111");
  }
  for(const [word,trigger,lock,edited] of [
    ["-",null,3140],["0",null,2220],["1",2140,null,5520],["00",null,4780,330],
    ["01",12186,null,15980],["10",null,3330,3330],["11",16670,null,29130]
  ]){
    const s=replayStorage({mode:"qcycle",word});
    assert.deepEqual([s.signal.first,s.signal.locked],[trigger,lock]);
    assert.equal(s.canFlip,!!edited);
    for(let t=0;t<s.end;t++)assert.notEqual(s.read(t,0,2),"01");
    if(edited){
      const d=replayStorage({mode:"qcycle",word,flip:true});
      assert.equal(d.end,edited);
      assert.equal(d.signal.first,word==="00"?330:null);
    }
  }
  for(const [word,when] of [["-",6060],["0",3980],["1",15390],["00",1120],["01",1630],["10",18260],["11",4370]]){
    const s=replayStorage({mode:"qfirst",word});
    assert.equal(s.end,when);
    assert.equal(s.signal.first!==null,word.includes("1"));
    if(s.canFlip)assert.equal(replayStorage({mode:"qfirst",word,flip:true}).signal.first,null);
  }
  for(const [word,flip,when] of [["-",false,2390],["0",false,1260],["1",false,3036],["1",true,4180]]){
    const s=replayStorage({mode:"qsieve",word,flip});
    assert.equal(s.end,when);
    assert.deepEqual(s.signal.returns,when===3036?[16,2756]:[16]);
    assert.equal(s.signal.first,when===3036?3036:null);
    if(s.signal.first)assert.equal(s.events.at(-1).raw,"111100010111010101001000000");
  }
  for(const word of ["1","0","0010","0000","0".repeat(31)+"1"])for(const flip of [false,true]){
    const s=replayStorage({mode:"aperture",word,flip});
    const i=word.includes("1")?word.indexOf("1"):word.length-1;
    const report=6*(5*word.length+5*i+9)+1;
    assert.equal(s.signal.first,word.includes("1")?report+(flip?3:0):flip?report:null);
    if(s.signal.first)assert.deepEqual(s.events.filter(e=>e.id!=="Check").slice(-4).map(e=>e.raw),["10","01","00","01"]);
  }
  for(const mode of ["qcycle","qfirst","qsieve","aperture"])
    assert.throws(()=>storageRun(null,{mode,word:"010?"}));
  for(const s of [a,b,c])for(const t of [0,1,31,32,63,64,s.end-1]){
    for(const r of [-512,-31,-3,0,7,9,32,149,150,292,370]){
      const x=t+r;
      assert.equal(s.cell(t+1,x+1),s.cell(t,x)^(s.cell(t,x+1)|s.cell(t,x+2)));
    }
  }
  for(const word of ["0","1"])for(const flip of [false,true]){
    const s=replayStorage({mode:"qcontact",word,flip});
    assert.deepEqual(s.edit,[5824,51326]);
    assert.equal(s.events[4].value,word==="1"?"0":"1");
    const on=(word==="0")!==flip;
    assert.deepEqual(s.qcontact,{first:on?134155:null,locked:on?null:134214,capture:5824});
    assert.equal(s.events.at(-1).value,on?"01":"00");
  }
}
{
  const [a,b]=["000","001"].map(word=>replayStorage({mode:"tagmark",word}));
  assert.deepEqual(a.tagmark.launches.map(s=>s.t),[0,96,1632,42592]);
  assert.deepEqual(b.tagmark.launches.map(s=>s.t),[0,96,4704,29280]);
  assert.deepEqual(a.tagmark.launches.map(s=>s.triple),["101","011","111","000"]);
  assert.deepEqual(b.tagmark.launches.map(s=>s.triple),["101","011","110","000"]);
  assert.deepEqual(a.tagmark.launches.map(s=>s.active),[0,0,0,0]);
  assert.deepEqual(b.tagmark.launches.map(s=>s.active),[0,0,1,0]);
  assert.equal(a.read(0,0,150),b.read(0,0,150));
  for(const s of [a,b])for(const t of [32,4704])assert.equal(s.cell(t,t+119),1);
  assert.throws(()=>storageRun(null,{mode:"tagmark",word:"011"}));
}
for(const mode of ["walk","slots","reclaim"])for(let h=0;h<(mode==="walk"?8:16);h++){
  const [s,a]=[false,true].map(flip=>replayStorage({mode,word:String(h),flip}));
  assert.deepEqual(a.seed,s.seed);
  assert.deepEqual(s.events.filter(e=>e.tick<=s.edit[0]).map(e=>e.raw),
    a.events.filter(e=>e.tick<=a.edit[0]).map(e=>e.raw));
  const value=(r,t)=>r.events[r.index(t)].value;
  assert.notEqual(value(s,s.comparison),value(a,s.comparison));
  if(mode==="walk"){
    assert.deepEqual([value(s,120),value(a,120),value(s,144),value(a,144)],["00","00","01","10"]);
  }else{
    let mask=2*h+1;
    for(const {t,addr,after,mask:next} of s.slots.records){
      let j=0;
      while(mask>>j&1)j++;
      assert.equal(addr,j);
      assert.equal(after-t,mode==="slots"?46*2**j:92);
      mask=mode==="slots"?mask+2**j:mask+2;
      assert.equal(next,mask);
    }
  }
}
for(const [mode,word] of [["walk","8"],["tagqueue","101"],["slots","-1"],["reclaim","16"],["tide","33/1"],["tide","0/"]])
  assert.throws(()=>storageRun(null,{mode,word}));
for(const [state,table] of [["1","0"],["0",""],["1","1"]].entries()){
  for(const word of ["0","1","00","01","10","11"]){
    const s=replayStorage({mode:"tagqueue",word,state});
    let tape=word;
    for(const [i,step] of s.tagqueue.steps.entries()){
      assert.equal(step.head.symbol,tape[0]??"empty");
      if(step.saved){
        const width=step.saved.length;
        for(const t of [step.head.end,step.end])assert.equal(s.read(t,t-1-width,width),step.saved);
      }
      tape=tape.slice(1)+(tape[0]==="1"?table[i%2]:"");
    }
    if(state===0&&word==="1"){
      assert.deepEqual(s.tagqueue.steps.map(e=>e.end),[12544,80128,129280,522496]);
      assert(s.tagqueue.halt);
    }
    if(state===1&&word==="10"){
      assert.equal(s.tagqueue.steps[0].saved,"1011100110000000000000000000001");
      assert.equal(s.end,514304);
    }
    if(state===2&&word==="1")assert(!s.tagqueue.halt);
  }
}
for(const n of [0,1,3,32])for(const tail of ["1101","0101"]){
  const T=42*n+24;
  const [a,b]=[0,1].map(state=>replayStorage({mode:"tide",word:n+"/"+tail,state}));
  assert.deepEqual(a.tide.path.slice(0,T+1),b.tide.path.slice(0,T+1));
  for(const s of [a,b]){
    assert.equal(s.tide.first,T+1+s.state);
    assert.equal(s.tide.loss,s.state?0:1+Number(tail[0]));
    assert(T+1-s.tide.mark>=2*T+2);
  }
}
for(const flip of [false,true]){
  for(let i=0;i<8;i++){
    const word=i.toString(2).padStart(3,"0");
    const s=replayStorage({mode:"threegate",word,flip});
    const launch=i^Number(flip&&s.edit[0]===0);
    assert.equal(s.cell(14,-1),+(launch!==5));
  }
  for(const state of [0,1]){
    const s=replayStorage({mode:"threegate",word:"101/256",state,flip});
    assert.equal(s.cell(1330,-189),state^flip);
    assert.equal(s.cell(1316,-179),1-state);
    for(const word of ["0/0","1/0","3/2","4/0","6/6"]){
      const r=replayStorage({mode:"equity",word,state,flip});
      const [a,b]=word.split("/").map(Number);
      assert.equal(r.comparison,46*(a-b)+3866);
      const test=r.equity.tests.find(v=>v.t===r.comparison);
      assert.equal(test.flag,1^state^flip);
      assert.equal(test.pair,(a+1+(state^flip))+"/"+(a+1));
    }
    const q=replayStorage({mode:"sweepread",word:state?"5/6":"1/2",flip});
    assert.equal(q.cell(33312,33312-27),state^flip);
    assert.equal(q.end,flip?33312:state?145344:46528);
    const d=replayStorage({mode:"tritloop",word:state?"2/2":"0/2",flip});
    assert.equal(d.cell(12512,12485),1^state^flip);
    assert.equal(d.end,flip?12512:state?89536:56768);
  }
}
for(const depth of [64,128,256,512,1024,2048,4096,8192,16384]){
  const traces=[];
  for(const state of [0,1]){
    const s=replayStorage({mode:"threegate",word:"101/"+depth,state});
    traces.push(Array.from({length:s.threegate.visits+1},(_,k)=>s.cell(14*k,1-2*k)));
  }
  assert.deepEqual(traces[0].slice(0,-1),traces[1].slice(0,-1));
  assert.notEqual(traces[0].at(-1),traces[1].at(-1));
}
for(const mode of Object.keys(controllerModes)){
  const s=replayStorage({mode});
  assert.equal(s.events[0].tick,0);
  assert.equal(s.events.at(-1).tick,s.end);
  for(let i=1;i<s.events.length;i++)assert.ok(s.events[i].tick>s.events[i-1].tick, mode);
}
for(const {hex:word} of GATES)for(let state=0;state<4;state++){
  const result=(parseInt(word,16)>>((state>>1)+2*(state&1)))&1;
  for(const flip of [false,true]){
    const s=storageRun(null,{mode:"recall",state,word,flip});
    assert.equal(+(s.first!==null),result^flip);
    assert.equal(s.bank[parseInt(word,16)].bit,result);
    assert.equal(s.cell(300,2),0);
    const k=2*state+Number(flip),r=storageRun(null,{mode:"gate8",state:k,word});
    assert.equal(r.cell(64,1),result);
    assert.equal(r.cell(72,1),1-(result&flip));
  }
  const selected=storageRun(null,{mode:"select",word,state});
  assert.equal(+(selected.first!==null),result);
  const placed=replayStorage({mode:"beacon",word,state});
  assert.equal(placed.west,result);
  assert(placed.lamps.length>0);
}
for(let state=0;state<4;state++){
  for(const flip of [false,true]){
    const r=replayStorage({mode:"recall",word:"8",state,flip});
    if(state===3)assert.equal(r.first,flip?null:626);
    replayStorage({mode:"quick",word:state&1?"4CB3F1163":"95AEBB",flip});
    replayStorage({mode:"front",word:state.toString(2).padStart(2,"0"),state:+flip});
    replayStorage({mode:"twin",word:"10/11/00/01",state,flip});
    const m=replayStorage({mode:"live",state,flip,word:"2330/2330/2330"});
    assert.equal(m.decisions[0].next,+"2330"[state^flip]);
    const k=2*state+Number(flip);
    replayStorage({mode:"chain8",word:k.toString(2).padStart(3,"0")});
    replayStorage({mode:"gate8",word:"8",state:k});
    for(const word of ["8","6"]){
      const s=replayStorage({mode:"reload",word,state:k});
      const v=parseInt(word,16)>>((state>>1)+2*(state&1))&1;
      assert.equal(s.cell(2900,2),v);
      assert.equal(s.cell(3000,2),1-(v&flip));
      assert.equal(s.first,v&flip?null:3001);
    }
  }
  replayStorage({mode:"select",state});
  const r=replayStorage({mode:"adder",word:state.toString(2).padStart(2,"0")});
  assert.equal(r.visits[63].q+2*r.visits[64].q,(state>>1)+(state&1));
}
for(const word of ["?","111?01","-?","1?1?"])
  replayStorage({mode:"storecmd",word});
for(const word of ["811/1/?/610/1","611/1/?/810/0","0/?/800/1"])
  replayStorage({mode:"tasks",word});
for(const state of [0,1])for(const flip of [false,true]){
  for(const mode of ["mini","supply","target"]){
    const s=replayStorage({mode,word:"11100100",state,flip});
    for(const {x,b,d,w} of s.stages)assert.equal(w,d^(x&b));
  }
  replayStorage({mode:"mini",state,word:"-",flip});
}
for(const word of ["00000000","11111111","00011100","10100001"]){
  const s=replayStorage({mode:"schedule",word});
  assert.equal(s.visits.map(x=>x.q).join(""),word);
}
for(const [mode,word] of [["schedule","1"],["adder","11a"],["tasks","611/12"],["reload","Z"],
  ["select","A0"],["quick","01"],["beacon","."],["chain8","2"],["live","2340"],["supply","1"],
  ["twin","01/02"],["recall","16"],["front",""],["mini","1-1"],["storecmd","a"]])
  assert.throws(()=>storageRun(null,{mode,word}));


// Exercise every gate selection and both branches of the live capture.
for(const state of [0,1,2,3]){
  const a=state>>1,b=state&1;
  for(const flip of [false,true]){
    for(const {hex:g} of GATES)for(const {hex:h} of GATES){
      const value=(gate,x,y)=>parseInt(gate,16)>>(x+2*y)&1;
      for(const input of ["A","B"]){
        const s=storageRun(null,{mode:"compose",state,word:g+"/"+h+"/"+input,flip});
        const f=s.flow,v=value(g,a,b)^Number(flip);
        assert.equal(f.hits.length,2);
        assert.equal(f.v,v);
        assert.equal(f.z.bit,value(h,input==="A"?a:b,v));
        assert.equal(s.cell(s.edit[0]+4,1),v);
        assert(f.z.t+4<=f.limit&&f.limit<=344);
      }
      const s=storageRun(null,{mode:"outputs",state,word:g+"/"+h,flip});
      const v=b^Number(flip);
      assert.equal(s.flow.y.bit,value(g,a,v));
      assert.equal(s.flow.z.bit,value(h,a,v));
    }
    for(const word of ["6/2/A","A/B/B","7/7/B","4/8/A"])replayStorage({mode:"compose",state,word,flip});
    for(const word of ["6/8","F/0","7/9"])replayStorage({mode:"outputs",state,word,flip});
  }
  for(const word of ["T","NNNN","TNNNTT"])replayStorage({mode:"travelpair",word,state});
  for(const word of ["1","010"])replayStorage({mode:"frontnor",word,state});
}
for(const [mode,word] of [["compose","6/8"],["compose","6/F/D"],["outputs","B/10"],["frontnor","02"],["travelpair","NA"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// Test command releases and the physical count at every pass.
for(let n=0;n<=12;n++){
  const s=replayStorage({mode:"unary",word:String(n)});
  assert.equal(s.first,[4,92,264,308][n]??null);
  if(n===3)assert.deepEqual(s.counts.filter(e=>e.delta).map(e=>e.t),[8,28,52,96,116,164,184,224,268]);
}
for(const state of [0,1,2,3]){
  for(const {hex:g} of GATES)for(const {hex:h} of GATES){
    const word=g+"/"+h;
    const d=storageRun(null,{mode:"policy",state,word:word+"/1"});
    const r=storageRun(null,{mode:"handoff",state,word});
    assert.deepEqual(d.counts,r.counts);
  }
  for(const word of ["6/8/0","8/A/5","5/F/12"])replayStorage({mode:"policy",word,state});
  for(const word of ["6/8","F/0"])replayStorage({mode:"handoff",word,state});
  for(const flip of [false,true]){
    replayStorage({mode:"counterflip",word:"6",state,flip});
    replayStorage({mode:"drive",word:"R",state,flip});
    replayStorage({mode:"drive",word:"Q",state,flip});
  }
  for(const word of ["8","6"]){
    replayStorage({mode:"dualread",word,state});
    replayStorage({mode:"third",word,state:2*state+1});
  }
  for(const {hex:word} of GATES)replayStorage({mode:"bankpoll",word,state});
  replayStorage({mode:"bankroute",word:"3",state});
}
for(const [mode,word] of [["policy","6/8/13"],["policy","0"],["handoff","0/33"],["unary","-1"],
  ["third","10"],["drive","2"],["bankflip","0"],["bankroute","13"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// Verify fresh-site returns and variable instruction times.
for(let state=0;state<4;state++){
  const ordinary=replayStorage({mode:"remote",state,word:"238"});
  assert.equal(ordinary.reads.at(-1),+(state===0||state===3));
  assert.deepEqual(ordinary.reads.slice(2,12),Array(10).fill(0));
  for(const {hex:g} of GATES)for(const {hex:h} of GATES){
    const p={mode:"pace",state,word:g+"/"+h};
    const orig=storageRun(null,p),alt=storageRun(null,{...p,flip:true});
    const gap=s=>s.intervals.find(e=>e.t===s.edit[0]-3).gap;
    assert.equal(gap(orig)+gap(alt),24);
  }
  for(const flip of [false,true])replayStorage({mode:"pace",word:"6/E",state,flip});
}
for(const flip of [false,true]){
  for(const word of ["35","1088"])assert.equal(replayStorage({mode:"quad",word,flip}).reads.at(-1),1-Number(flip));
  for(const word of ["238","510"])assert.deepEqual(replayStorage({mode:"remote",word,flip}).alarms,flip?[]:[3299]);
  for(const state of [0,1]){
    const s=replayStorage({mode:"switch",word:"3000/3110/3001/3111",state,flip});
    assert.equal(s.trace.length,8);
  }
}
for(let state=0;state<16;state++){
  const p={mode:"radial",state,word:"6"};
  const s=replayStorage(p);
  if(s.canFlip)replayStorage({...p,flip:true});
  else assert.throws(()=>storageRun(null,{...p,flip:true}));
}
for(let state=0;state<8;state++){
  for(const n of [0,13,38,39,40,52,128])replayStorage({mode:"timed",word:String(n),state});
  for(const flip of [true,false])replayStorage({mode:"contact",word:state.toString(2).padStart(3,"0"),flip});
  const {events}=replayStorage({mode:"ripple",state,word:"16"});
  assert.equal(events[0].value,events[8].value);
  assert.equal(new Set(events.map(e=>e.value)).size,8);
}
const launches=new Set();
for(let i=0;i<128;i++){
  const p={mode:"dyadic",word:String(i)};
  const {chain}=i%31===0?replayStorage(p):storageRun(null,p);
  launches.add(String(chain[0].x)+chain.map(e=>String(e.b)+e.z).join(""));
}
assert.equal(launches.size,128);
for(const word of ["100000000","111111111","000000000"])assert.equal(replayStorage({mode:"transit",word}).all,1685);
for(const [mode,word] of [["pace","AB"],["quad","1"],["remote","35"],["radial","11"],["transit","1"],["dyadic","128"],["timed","129"],
   ["switch","4101"],["contact","1011"],["ripple","0"]])assert.throws(()=>storageRun(null,{mode,word}));

// Verify balanced arrivals, the moving counter and the two detector reports.
for(const state of [0,1,2,3,4,5,6,7]){
  for(const flip of [false,true]){
    const s=replayStorage({mode:"counted",state,flip});
    const value=(state>>1&1)^(state&1)^Number(flip);
    const start=value?1:(state>>2)*2;
    assert.equal(s.events[s.index(684)].value,String(start));
    assert.equal(s.route.hits.length,start===2?3:0);
    for(const word of ["7","163","274"])replayStorage({mode:"outpost",state,word,flip});
    if(state<4){
      for(const word of ["6/2/A","1/F/B","8/6/B"])replayStorage({mode:"marked",state,word,flip});
      for(const word of ["NOT","OR"])replayStorage({mode:"remotegate",state,word,flip});
      for(const mode of ["far","quarter"])replayStorage({mode,word:"8/8/6/1?0-1?",state,flip});
    }
    if(state<2){
      for(const word of ["168","248"])replayStorage({mode:"returnline",state,word,flip});
      replayStorage({mode:"addressed",word:"0123",state,flip});
    }
  }
  if(state<4)for(const mode of ["far","quarter"])for(const word of ["0/0/1","8/9/6","9/8/6"])replayStorage({mode,word,state});
}
for(const word of ["16/0/0/ABM","0/8/1","1/F/2/M","12/7/0/ABMMABBBA"])replayStorage({mode:"counted",word});
for(const word of ["1/1","32/FFFFFFFF"])replayStorage({mode:"distance",word});
for(const word of ["0/1001","12/1101","13/1101","30/01"]){
  const s=replayStorage({mode:"compass",word});
  if(word.startsWith("1"))assert.equal(s.events[s.index(2691)].value,word.startsWith("12")?"1":"0");
}
for(const word of ["1","000000","111111","101000","1000000000000000"]){
  for(const state of [0,1]){
    const orig=replayStorage({mode:"borrow",word,state});
    assert.equal(parseInt(orig.result,2)+state,parseInt(word,2)+(orig.carry<<word.length));
    if(state)replayStorage({mode:"borrow",word,state,flip:true});
  }
}
for(let state=0;state<4;state++)for(const g of GATES)for(const h of GATES)for(const keep of ["A","B"]){
  const p={mode:"marked",state,word:g.hex+"/"+h.hex+"/"+keep};
  for(const flip of [false,true])storageRun(null,{...p,flip});
}
for(const [mode,word] of Object.entries({counted:"0/5/4",quarter:"-1/3/F",far:"3/5/Z",distance:"3/2",borrow:"121",compass:"31/1",outpost:"1",remotegate:"AND",addressed:"24",marked:"6/1/D",returnline:"22"}))
  assert.throws(()=>storageRun(null,{mode,word}));

// Observe every digit, countdown, detector and comparison on the physical row.
for(let k=0;k<=3;k++)for(let n=0;n<=3;n++){
  const s=replayStorage({mode:"junction",word:k+"/"+n});
  assert.equal(s.meeting.hit,4141*Math.min(k,n));
  assert.equal(s.meeting.order,k<n?"<":k===n?"=":">");
  assert.equal(+s.events.at(-1).value,Number(k===n));
}
for(const flip of [false,true]){
  for(const word of ["0/0/1","1/1/00101","1/2/00101","2/2/01","3/5/001101"]){
    const s=replayStorage({mode:"eqcounter",word,flip});
    const [k,n]=word.split("/");
    assert.equal(s.meeting.visits[0].measured,Number(k===n)^Number(flip));
  }
  for(const state of [0,1])for(const word of ["3/00101","4/00101","12/01","30/10"])replayStorage({mode:"port",state,flip,word});
}
for(const [mode,word] of [["junction","4/1"],["port","1/101"],["eqcounter","2/1/010"]])assert.throws(()=>storageRun(null,{mode,word}));
for(const mode of ["twopass","fourpass"]){
  for(const word of ["11","0000","000011","10110110","010101010101"])for(const flip of [false,true])replayStorage({mode,word,flip});
}
for(let state=0;state<8;state++){
  for(const word of ["6","8/01?","17/1?0-1?"])for(const flip of state>=4?[false,true]:[false])replayStorage({mode:"stagger",word,state,flip});
  if(state<4){
    for(const word of ["7","10/1?","29/1?0-1?"])for(const flip of [false,true])replayStorage({mode:"rate",word,state,flip});
    for(const word of ["4","6","13","23","35"])replayStorage({mode:"rhythm",word,state});
    if(state<3)for(const word of ["13","24","35"])replayStorage({mode:"rhythm",word,state,flip:true});
  }
}
for(const [mode,word] of [["twopass","1x"],["fourpass","1"],["stagger","5"],["rate","2"],["rhythm","3"]])assert.throws(()=>storageRun(null,{mode,word}));

for(const [word,value] of [["0",3],["1",0],["110",0],["010101010101",1859],["000000000001",19449],
                           ["000000000000",68012],["010100110100",2207],["111111111111",2009]]){
  const s=replayStorage({mode:"scanner",word});
  assert.equal(s.scanner.value,value);
  assert.equal(s.scanner.passes.map(r=>r.out).join(""),word);
  assert.equal(s.scanner.passes.map(r=>r.count).join(""),word);
}
for(const flip of [false,true]){
  const s=replayStorage({mode:"scanraw",word:"0/3",flip});
  assert.equal(s.scanner.passes[1].raw,flip?"101":"010");
  assert.equal(s.scanner.passes.map(r=>r.count).join(""),flip?"000":"110");
  replayStorage({mode:"scanraw",word:"262143/12",flip});
}
for(const [mode,word] of [["scanner","0012"],["scanner","1".repeat(13)],["scanraw","0/13"],["scanraw","262144/2"]])
  assert.throws(()=>storageRun(null,{mode,word}));

for(const state of [0,1,2,3])for(const g of GATES){
  const s=replayStorage({mode:"writegate",word:g.hex,state});
  assert.equal(s.writing.steps[2].stored,parseInt(g.hex,16)>>((state>>1)+2*(state&1))&1);
}
for(const [word,state] of [["77",7],["6D",4],["8A",6],["16",2],["6C",3],["6B",5],["69",1],["0F",0]]){
  for(const flip of [false,true]){
    const s=replayStorage({mode:"gatepair",state,word,flip});
    const [g,f]=Array.from(word,c=>parseInt(c,16)),[a,b,c]=Array.from(state.toString(2).padStart(3,"0"),Number);
    const x=(g>>(a+2*b)&1)^Number(flip),answer=f>>(x+2*c)&1;
    assert.equal(s.writing.steps[2].stored,x);
    assert.equal(s.writing.steps[4].stored,answer);
    assert.deepEqual(s.writing.hits,answer?[11489]:[]);
  }
}
for(const word of ["0/S","78/10S","120/10SI00SI","1886975/11S1S"])replayStorage({mode:"write",word});
for(const [mode,word] of [["write","-1/I"],["write","1/D"],["write","1/111111111"],["gatepair","F"],["writegate","GG"]])
  assert.throws(()=>storageRun(null,{mode,word}));

for(const word of ["1","101","11010","00100","00101","1111111111"]){
  const s=replayStorage({mode:"dfa",word,state:0});
  assert.equal(s.duet.steps.at(-1).state,Number(word.includes("101")));
  assert.equal(s.end,150+3040*(word.length+1));
  assert.equal(s.cell(s.end,4),Number(word.includes("101")));
}
for(const word of ["0","10","110","1011"]){
  const s=replayStorage({mode:"dfa",word:"0213/1023/1/"+word,state:0});
  assert.equal(s.duet.steps.at(-1).state,Number(parseInt(word,2)%3===0));
}
for(const state of [0,1,2,3]){
  const s=replayStorage({mode:"duetgates",word:"86/3A/76",state});
  let i=state;
  for(const step of s.duet.steps.slice(1)){
    const [g,h]=Array.from(step.label,c=>parseInt(c,16));
    i=(g>>i&1)+2*(h>>i&1);
    assert.equal(i,step.state);
    assert.equal(step.r*2+step.q,i);
  }
  const cyclic=replayStorage({mode:"duetloop",word:"3A",state});
  assert.equal(cyclic.duet.steps[4].state,state);
  const final=replayStorage({mode:"duetwatch",word:"3A",state});
  assert.equal(final.first,state<2?16721:null);
}
for(const word of ["AC","76","86/3A","77/88/F0"])replayStorage({mode:"duetloop",word,state:1});
for(const word of ["AC","86","00"])replayStorage({mode:"duetwatch",word,state:3});
for(const [mode,word] of [["dfa","A"],["dfa","101<"],["dfa","11111111111"],["dfa","0203/1133/8/"],["duetgates","1G"],["duetloop","AA/BB/CC/DD"],["duetwatch","77/86"]])
  assert.throws(()=>storageRun(null,{mode,word}));

for(const state of [0,1]){
  for(const word of ["0/0","12/4001","4567/99999999","71342061/2","7123412365412345/3"]){
    const q=replayStorage({mode:"quadops",word,state});
    assert.equal(q.quad.all[0].flag,state);
    assert.equal(q.quad.all.length,1+2*word.indexOf("/"));
    for(const {i,datum:d,flag:p,bit:y,op} of q.quad.all.slice(0,-1)){
      assert.equal(y,[0,p*(1-d),p*d,p,1-p,1-p*d,+(p<=d),1][op],i);
      assert.equal(y,q.quad.all[i+1].flag);
    }
  }
  for(const word of ["12","32","99"]){
    const s=replayStorage({mode:"lasting",word,state});
    for(let i=0;i+12<=s.signs.length;i++){
      assert.ok(s.signs.slice(i,i+12).includes("Copy"));
      assert.ok(s.signs.slice(i,i+12).includes("Complement"));
      assert.ok(s.signs.slice(i,i+10).some(s=>s!=="Same value"));
    }
  }
  for(const word of ["0I","3S","1I/2I","4S/1I/00","51/0S"]){
    const s=replayStorage({mode:"journey",word,state});
    const bits=word.split("/").reduce((x,[,op])=>op==="I"?1-x:op==="S"?x:+op,state);
    assert.equal(+s.events.at(-1).value,bits);
  }
  for(const [mode,words] of [["speednand",["50","51","91","51/60","60/91/71"]],["vault",["00","01","31","21/00","30/21/31"]]]){
    for(const word of words){
      const s=replayStorage({mode,word,state});
      let h=state;
      for(const step of s.repeat.steps){
        assert.equal(h,step.h);
        h=1-h*step.arg;
        assert.equal(step.result,h);
      }
      if(s.canFlip)replayStorage({mode,word,state,flip:true});
      else assert.throws(()=>storageRun(null,{mode,word,state,flip:true}));
    }
  }
}
for(const word of ["00","01","10","11"]){
  const [a,b]=[...word].map(Number);
  const c=replayStorage({mode:"cues",word});
  assert.equal(c.events[2].tick-c.events[1].tick,[27,12,15,3][2*a+b]);
  assert.equal(+c.events[2].value,1-a*b);
  for(const last of [0,1])for(const flip of [false,true]){
    const n=replayStorage({mode:"sampler",word:word+last,flip});
    assert.equal(n.cell(54,7),1-(a|b));
    assert.equal(n.cell(103,10),last);
    assert.equal(n.cell(108,7),1-(((1-(a|b))^Number(flip))|last));
  }
  const pair=replayStorage({mode:"quadpair",word});
  const outputs=pair.quad.stages.map(s=>s.values[1]);
  assert.deepEqual(outputs,[1-a*b,+(a<=b),a|b,+(b<=a),1-a*b]);
  const chain=replayStorage({mode:"cascade",word});
  assert.deepEqual(chain.quad.stages.map(s=>s.values[1]),[1-a*b,+(a<=b),1-a*b,+(b<=a)]);
  assert.deepEqual(chain.quad.stages.map(s=>s.values[2]),[+(a<=b),1-a*b,+(b<=a),1-a*b]);
  assert.deepEqual(chain.quad.hits,a*b?[78336]:[]);
}
for(const word of ["0","1"])for(const flip of [false,true]){
  const q=replayStorage({mode:"quadrecall",word,flip});
  assert.equal(q.cell(3816,1),1-(+word^Number(flip)));
  assert.deepEqual(q.quad.hits,q.cell(3816,1)?[]:[4080]);
}
for(const j of [0,1,15,23,31,38,39]){
  const q=replayStorage({mode:"quadlag",word:String(j),flip:true});
  assert.equal(q.quad.hits[0],272*(17+j));
}
{
  const q=replayStorage({mode:"cascade",word:"11",flip:true});
  assert.deepEqual(q.quad.stages.map(s=>s.values[1]),[1,0,1,0]);
  assert.deepEqual(q.quad.stages.map(s=>s.values[2]),[0,1,0,1]);
  assert.deepEqual(q.quad.hits,[]);
}
for(const [mode,word] of [["quadops","081/1"],["quadlag","40"],["quadrecall","00"],["quadpair","01/2"],["cascade","0"],
  ["speednand","41"],["vault","41"],["sampler","11"],["cues","12"],["journey","30/1X"],["lasting","11"]])
  assert.throws(()=>storageRun(null,{mode,word}));
assert.throws(()=>storageRun(null,{mode:"cascade",word:"10",flip:true}));
{
  const {row,evolve}=await import("../../docs/engine.mjs");
  const {packedOrbit}=await import("../../docs/weighted-engine.mjs");
  for(const seed of [row("0"),row("0110",-4,"010"),row("0",-47,"11","10")]){
    for(const end of [94,105,129]){
      const edits=new Map([[70,21],[0,0],[15,-12],[16,8],[17,93],[31,10],[45,-29],[46,52],[80,-30]]);
      const ref=evolve(seed,end,-60,120,edits);
      const sim=packedOrbit(seed,end,-60,120,edits);
      for(let j=0;j<2*(end+1);j++){
        const t=j%2?end-(j>>1):j>>1;
        assert.equal(sim.read(t,ref.origin+t,ref.rows[t].length),ref.rows[t].join(""));
      }
    }
  }
}

// Both sweep layouts have two freely chosen records.
for(let j=0;j<16;j++){
  const word=j.toString(2).padStart(4,"0");
  const [a,y,z,w]=Array.from(word,Number);
  const s=replayStorage({mode:"twowrites",word});
  assert.equal(s.events[1].value,[1-a,y^a,z^(1-a),w^(a?z:y)].join(""));
  assert.equal(s.events[4].value,word);
  assert.equal(s.events[8].value,word);
  const pair=word.slice(2),g=a&y,bit=g?z:w;
  const r=replayStorage({mode:"routed",word:word.slice(0,2)+"/"+pair});
  assert.equal(r.events[2].value,[z^g,w^(1-g)].join(""));
  assert.equal(+r.events[4].value,g^bit^1);
  assert.equal(+r.events[8].value,g);
  for(const t of [4096,8192])assert.equal(r.cell(t,t-27)+""+r.cell(t,t-29),pair);
}
for(const cmd of ["00","01","10","11"]){
  const enabled=Number(cmd==="11");
  const tape="10100110";
  const s=replayStorage({mode:"glider",word:cmd+"/"+tape});
  assert.equal(s.events.filter(e=>e.id==="Out").map(e=>e.value).join(""),enabled?tape:"00000000");
  for(const triples of ["000001010011","100101110111","010100111001"]){
    const f=replayStorage({mode:"seam",word:cmd+"/"+triples});
    const writes=f.events.filter(e=>e.id==="Write");
    for(const [i,triple] of triples.match(/.../g).entries()){
      const [p,d,u]=Array.from(triple,Number);
      const t=595+i*765;
      assert.deepEqual(writes.slice(2*i,2*i+2).map(e=>[e.tick,+e.value]),
        [[t,d^(enabled&(1-p))],[t+(d?375:390),(1-d)^(enabled&(1-u))]]);
    }
  }
}
for(const state of [0,1])for(let n=-4;n<=4;n++){
  const s=replayStorage({mode:"duplex",word:String(n),state});
  assert.deepEqual(s.hits,n*(state?1:-1)<=0?[310*Math.abs(n)]:[]);
  assert.deepEqual(s.schedule[1].map(e=>e.result.replace("−","-")).map(Number),
    Array.from({length:8},(_,i)=>n+(2*state-1)*(i+1)));
}
for(const [mode,word] of [["twowrites","000"],["routed","1/00"],["glider","10/000000000"],
  ["seam","11/01"],["seam","11/000000000000000"],["duplex","-0"],["duplex","5"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// Check the program and spacers as well as the four displayed bits.
for(const word of ["0000","4111","7FFF","13AF"]){
  for(let state=0;state<16;state++){
    const s=replayStorage({mode:"fourkey",word,state});
    const seen=s.events.map(e=>e.value);
    assert.equal(seen[0],state.toString(2).padStart(4,"0"));
    assert.equal(seen[0],seen[16]);
    assert.equal(new Set(seen).size,s.four.period);
    if(word==="4111")assert.equal(s.four.period,16);
    if(word==="0000")assert.equal(s.four.period,1);
    memories.at(-1).samples=s.events.map(e=>[e.tick,e.tick,s.read(e.tick,e.tick,54)]);
  }
}
for(const [i,d] of [1,3,4,6,7,9,15,16,24,25,27,29,34].entries()){
  const s=replayStorage({mode:"carryscan",word:String(i)});
  const n=2**i,read=t=>s.cell(t,t-d);
  assert.equal(s.carry.d,d);
  assert.deepEqual([n,s.carry.write,2*n,s.carry.rewrite,3*n].map(read),[1,0,0,1,1]);
  if(i===3)assert.equal(read(12),1);
}
for(let y=0;y<=32;y++){
  const s=replayStorage({mode:"walltest",word:String(y)});
  let first=y===0?null:0;
  if(y&&y%4===0)first=[2,6,9,11][Math.log2((y&-y)/4)];
  assert.equal(s.wall.first,first);
}
for(const [mode,word] of [["fourkey","8000"],["fourkey","-100"],["fourkey","XYZ0"],
  ["walltest","33"],["walltest","-2"],["carryscan","01"],["carryscan","13"]])
  assert.throws(()=>storageRun(null,{mode,word}));

// These six circuits have independent physical seeds and native replays.
for(const word of ["1/3","0/2","2/4"]){
  const [left,right]=[0,1].map(state=>replayStorage({mode:"rayread",word,state}));
  assert.equal(left.ray.common,right.ray.common);
  assert.equal(left.ray.depth,right.ray.depth);
  assert.notEqual(left.cell(left.ray.loaded,left.ray.site),right.cell(right.ray.loaded,right.ray.site));
  assert.notEqual(left.ray.first===null,right.ray.first===null);
  for(const s of [left,right])assert.equal(s.end,s.ray.first??s.ray.locked);
  if(word==="1/3"){
    assert.deepEqual([left.ray.common,left.ray.depth,left.ray.first,right.ray.locked],[156,123,60083,61638]);
  }
}
for(let k=0;k<16;k++)for(const flip of [false,true]){
  const word=k.toString(2).padStart(4,"0"),[p,q,a,b]=[...word].map(Number);
  const s=replayStorage({mode:"shuttle",word,flip});
  const choose=(1-(p|q))^Number(flip);
  assert.equal(s.shuttle.choice,choose);
  assert.equal(s.cell(choose?3081:2270,1),1-(choose?b:a));
}
for(let k=0;k<8;k++){
  const input=k.toString(2).padStart(3,"0"),[c,a,b]=[...input].map(Number);
  for(const mem of ["","00","01","10","11"])for(const sign of mem?[0,1]:[0]){
    const word=input+(mem?"/"+mem:"")+(sign?"/1":"");
    for(const flip of [false,true]){
      const s=replayStorage({mode:"ribbon",word,flip}),{t,d,out}=s.ribbon;
      assert.equal(out,c^(a&(b^sign^Number(flip))));
      assert.equal(s.read(t,t-mem.length,mem.length+2),mem+out+a);
      if(!mem)assert.equal(s.cell(t,t+d),b^Number(flip));
    }
  }
  for(const flip of [false,true]){
    const s=replayStorage({mode:"mxloop",word:input,flip});
    assert.deepEqual(s.mixer.samples.slice(0,2),[a,b]);
    assert.equal(s.cell(246,7),((c|a)^Number(flip))|b);
  }
  for(const ops of ["E","S","C","SECESE","SECSECSECSEC","EEEEEEEEEEEE"]){
    const s=replayStorage({mode:"mxprogram",word:ops+"/"+input});
    assert.equal(s.mixer.hits.length,ops.split("E").length-1);
    assert.equal(s.cell(84+54*ops.length,7),0);
  }
}
for(let k=0;k<30;k++){
  const s=replayStorage({mode:"mxalarm",word:String(k)});
  assert.equal(s.arrival.first,101+108*k);
  assert.equal(s.signal.column.first,102+108*k);
  assert.deepEqual(s.arrival.alarms,Array.from({length:38-k},(_,i)=>102+108*(i+k)));
  assert.deepEqual(s.arrival.hits,Array.from({length:38},(_,i)=>[(i<k?104:101)+108*i,+(i<k)]));
}
for(const word of ["00","01","10","11"])for(const state of [0,1])for(const flip of [false,true]){
  const s=replayStorage({mode:"writeback",word,state,flip}),r=s.writeback;
  const [a,b]=[...word].map(Number),gate=1-(a&b),written=a&(gate^Number(flip&&state===1));
  assert.equal(s.read(0,111,2),word);
  assert.equal(s.read(11,108,2),String(gate).repeat(2));
  assert.equal(s.cell(22,113),written);
  if(!flip||!state||word==="10"){
    assert.equal(r.rearmed,true);
    assert.equal(r.reset,!(written^Number(flip&&!state)));
  }
  const first=flip?(state&&word==="11"?367:null):(word==="10"?351:null);
  assert.equal(r.first,first);
  if(first)assert.equal(s.end,first);
  else assert.equal(s.read(s.end,r.escape.site,2),"01");
}
for(const [mode,word] of [["writeback","100"],["writeback","0A"],["rayread","0/1"],["shuttle","010"],["ribbon","111/01/2"],["ribbon","00"],
  ["mxprogram","T/110"],["mxprogram","S".repeat(13)+"/011"],["mxloop","020"],["mxalarm","30"],["mxalarm","-1"]])
  assert.throws(()=>storageRun(null,{mode,word}));
for(const word of ["1/2","129/2","129/130","257/130","385/386"]){
  const [a,b]=word.split("/").map(Number);
  for(const state of [0,1])for(const flip of [false,true]){
    const r=replayStorage({mode:"renew",word,state,flip}).renew;
    const choice=state^Number(flip);
    assert.equal(r.answer,(a+1-choice===b+choice)?"11":"00");
    r.pair.forEach(([x,y,q],i)=>{
      assert.equal(x,a+Math.floor((i+1-choice)/2));
      assert.equal(y,b+Math.floor((i+choice)/2));
      assert.equal(q,i?choice^(i%2):state);
    });
  }
}
for(const word of ["3/2/6/5","3/4/6/5","1/0/1/1","5/4/10/9","5/5/6/1"]){
  const [A,B,U,V]=word.split("/").map(Number);
  for(const id of [-1,0,1,2,3]){
    if(id===3&&B+1!==A)continue;
    const {balances:r}=replayStorage({mode:"balances",word,state:Math.max(id,0),flip:id>=0});
    const address=Number(A===B+1)^Number(id===0||id===3);
    assert.equal(r.address,address);
    assert.equal(r.nextU,U+((U%4===1)?1:-1)*((1-address)^Number(id===1)));
    assert.equal(r.nextV,V-(address^Number(id===2)));
    assert.equal(r.answer,r.nextU===r.nextV?"11":"00");
  }
}
for(const word of ["10","10110","10101100","11111111","00000000"]){
  const [lo,hi]=[0,1].map(state=>replayStorage({mode:"listen",word,state}).listener);
  assert.deepEqual(lo.history,hi.history);
  assert.deepEqual(lo.film.map(x=>1-x),hi.film);
  assert.equal(lo.history.at(-1).known,word);
  assert.equal(lo.history[0].count,2**word.length);
  assert.equal(lo.history.at(-1).count,1);
  if(word==="10110")assert.equal(lo.index,21);
}
for(let x=0;x<4;x++)for(let y=0;y<4;y++){
  const word=x+"/"+y;
  const [a,b]=[false,true].map(flip=>replayStorage({mode:"gray",word,flip}));
  assert.equal(a.gray.received,1-b.gray.received);
  for(const s of [a,b])assert.equal(Number(s.events.find(e=>e.tick===s.gray.arrival).value),s.gray.received);
}
for(const state of [0,1])for(const pair of ["00","01","10","11"])for(const tests of ["","111","101"]){
  const d=replayStorage({mode:"deck",state,word:pair+"/"+tests+"/01"}).deck;
  assert.equal(d.other,+pair[1-state]);
  assert.equal(d.s,+pair[state]);
  assert.equal(d.answer,d.s&(1-d.other)&Number(!tests.includes("0")));
}
for(const [mode,word] of [["threegate","101/65"],["threegate","1"],["equity","1/2"],["tritloop","3/2"],["sweepread","1/3"],
  ["renew","129/258"],["renew","01/2"],["listen","1"],["listen","111111111"],["gray","4/0"],["gray","2"],
   ["balances","2/1/1/1"],["balances","3/0/6/5"],["balances","3/2/6/9"],["deck","10/111/0"]])
  assert.throws(()=>storageRun(null,{mode,word}));
const replayStorageRows=spawnSync(process.env.PYTHON??"python3",["tests/site/storage_reference.py"],
  {input:JSON.stringify(memories),encoding:"utf8",maxBuffer:1<<23});
assert.equal(replayStorageRows.status,0,replayStorageRows.stderr);
console.log("All "+new Set(memories.map(c=>c.mode)).size+" memory and readback circuits agree with independent physical replays on "+memories.length+" rows");
