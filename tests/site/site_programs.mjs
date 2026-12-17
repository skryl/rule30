import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {spawnSync} from "node:child_process";
import {strips} from "../../docs/parity-strips.mjs";
import {registerSite} from "../../docs/parity-orbit.mjs";
import {fixedProgram} from "../../docs/fixed-program.mjs";
import {examples,source,bobbin,limitedSeed} from "../../docs/bobbin-machine.mjs";
import {counterOrbit,tagOrbit} from "../../docs/program-orbit.mjs";
import {programs,execute} from "../../docs/universal-engine.mjs";

const seeds=spawnSync(process.env.PYTHON??"python3",["-c",`
import json
from research.flare.bobbin_two.flare_bobbin_two import inputs,stock,verify_source
from research.copper.lyre.copper_lyre import schedule
from research.track_chime.answer.track_chime_answer import array,xor_test,tape
def state(s):
    return [s.write,s.ones,bin(stock(s))[2:][::-1],verify_source(s)[1]=="empty"]
def predict(pairs):
    t=tape(pairs)
    return [t.prefix,t.width,t.later]
print(json.dumps([[state(s) for s in inputs()],
                  [[e.tick,e.site,e.head] for e in schedule("011")],
                  [predict(array("0010")),predict(xor_test(0,"1","0"))]]))
`],{encoding:"utf8"});
assert.equal(seeds.status,0,seeds.stderr);
const [fifos,crossings,predicted]=JSON.parse(seeds.stdout);
assert.equal(fifos.length,155);
for(const [write,active,patch,halt] of fifos){
  let word="";
  for(const residue of active)word+="0".repeat((5+residue-word.length%5)%5)+"1";
  word+="0".repeat((5+write-word.length%5)%5);
  assert.equal(limitedSeed(word).data,patch);
  const run=fixedProgram("limited",word);
  assert.equal(run.alarm!==null,halt,word);
  assert.equal(run.trace.halted,halt,word);
}
assert.throws(()=>fixedProgram("limited","111"));
for(const [id,tick] of Object.entries({x0:1348,y0:null,nand00:204,nand01:226,nand10:116,nand11:null})){
  const {alarm,sim}=fixedProgram(id);
  assert.equal(alarm,tick);
  for(let t=1;t<=(tick??sim.end);t++)assert.equal(!sim.cell(t,2)&&!sim.cell(t-1,2),t===tick);
}
for(const [id,at] of [["flag",14922],["quiet",null]]){
  const {alarm,events,sim,trace}=fixedProgram(id);
  assert.equal(alarm,at);
  const entries=events.slice(1).map(({tick,site,k})=>{
    assert.equal(sim.read(tick,site,8),trace.at(k).slice(0,8));
    return [tick,site,sim.read(tick,site,8)];
  });
  if(id==="flag")assert.deepEqual(entries,crossings);
}
const listener=fixedProgram("late","011",0);
assert.equal(listener.alarm,14922);
assert.equal(listener.sim.read(14922,-4,7),"0110100");
assert.equal(fixedProgram("late","011").alarm,16702);
assert.equal(fixedProgram("late","000").alarm,null);
for(const [index,id] of ["predict-or","predict-xor"].entries()){
  const {seed,trace}=fixedProgram(id),[prefix,width,last]=predicted[index];
  assert.equal(seed.data,"1001"+prefix);
  assert.equal(trace.frames[0].width,width);
  assert.equal(trace.frames[0].ones.at(-1),last);
}
for(const [input,tick] of [["00",2534],["01",834],["10",820],["11",659]]){
  const out=fixedProgram("predict-xor",input);
  assert.equal(out.alarm,tick);
  assert.equal(out.trace.terminal,input[0]!==input[1]);
  assert.equal(out.report.startsWith("Terminal"),out.trace.terminal);
  assert.equal(out.sim.cell(7,196),Number(input==="11"));
}
for(const input of ["0","1","0000","1000","0001","0010","1010"]){
  const out=fixedProgram("predict-or",input);
  assert.equal(out.trace.terminal,input.includes("1"));
  assert.equal(out.report.startsWith("Terminal"),out.trace.terminal);
}
for(const id of ["parity","even"]){
  const {alarm,word,trace,sim}=fixedProgram(id);
  assert.equal(alarm,word==="1"?521679:null);
  assert.equal(trace.halted,word==="1");
  if(trace.halted)assert.equal(trace.end,119348);
  assert.equal(trace.at(56804).slice(1569,1),String(sim.cell(312,260688)));
  assert.notEqual(sim.cell(312,260688),sim.cell(7488,257100));
  const hash=createHash("sha256");
  for(let t=0;t<=7744;t++)hash.update(sim.read(t,registerSite(t)-159,320));
  for(let t=0;t<11;t++)hash.update(sim.read(t,-157,320));
  for(let t=521358;t<=sim.end;t++)hash.update(sim.read(t,-157,320));
  assert.equal(hash.digest("hex"),strips[Number(word)].digest);
}
// Across instruction boundaries, every plotted cell must still obey
// the same recurrence as its three neighbours on the preceding row.
function check(orbit,limit){
  assert.equal(orbit.index(orbit.end),limit);
  for(const t of orbit.checkpoints){
    for(const p of orbit.probes(t)){
      if(p.tick<=orbit.end)assert.equal(orbit.cell(p.tick,p.site),p.value);
    }
    if(t===0)continue;
    const x=orbit.center(t);
    for(let i=x-3;i<=x+3;i++){
      const [a,b,c]=[...orbit.read(t-1,i-1,3)].map(Number);
      assert.equal(orbit.cell(t,i),a^(b|c));
    }
  }
}
for(const [id,,,input,,rules] of examples){
  const f=source(input,rules??bobbin,128);
  const orbit=tagOrbit(f);
  check(orbit,f.end);
  for(let k=0;k<f.end;k++)assert.equal(orbit.sample(17*k+6).value,+f.at(k).head,id);
}
for(const [,a,b,src] of Object.values(programs)){
  const run=execute(src,a,b);
  check(counterOrbit(run),run.history.length-1);
}
console.log("Full tag and counter orbits, all 155 fixed-site classes, flags, predictions and both parity replays passed");
