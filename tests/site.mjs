// Run with node tests/site.mjs from the repository root. No browser required.
import {loop} from "../docs/loop-engine.mjs";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {queue, branches} from "../docs/queue.mjs";
import { spawnSync } from "node:child_process";
import { GATES, INPUTS, PRINT, program, experiment } from "../docs/engine.mjs";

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
const result=spawnSync(process.env.PYTHON??"python3",["tests/site_reference.py"],{input:JSON.stringify(cases),encoding:"utf8"});
if(result.error)throw result.error;
assert.equal(result.status,0,result.stderr);
console.log(result.stdout.trim());

// Compare each ordinary and diagnostic run (including the first sample
// outside the advertised horizon) to the independent Python replay.
const templates=JSON.parse(readFileSync(new URL("../docs/queues.json",import.meta.url)));
const expected=spawnSync(process.env.PYTHON??"python3",["-c",[
  "import json, stationary",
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
  "import json, loop",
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
