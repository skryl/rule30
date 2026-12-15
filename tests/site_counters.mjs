import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {twoCounter} from "../docs/two-counter-engine.mjs";
import {counterGroups} from "../docs/two-counter-notes.mjs";

// Detect wrong links as well as links missing a file or a line number.
for(const [,entries] of counterGroups){
  for(const [title,,[file,ref,,line],demo] of entries){
    const src=readFileSync(new URL("../Rule30/"+file+".lean",import.meta.url),"utf8");
    const name=ref.split(".").at(-1);
    assert.match(src.split("\n")[line-1],new RegExp("^theorem (?:[\\w.]+\\.)?"+name+"\\b"),title);
    if(demo){
      const p=new URLSearchParams(demo.split("?")[1]);
      assert.equal(p.get("demo"),"counters");
      const s=twoCounter(p.get("mode"),+p.get("x"),+p.get("y"),p.get("edit")??"none");
      assert.deepEqual(s.hits,[+p.get("t")],title);
    }
  }
}

// Read every instruction directly from the simulated cells and compare
// with the six source labels. Edits are sampled before the diagnostic flip.
const input=[0,1,2,13,128,65535];
for(const mode of ["early","joint"])for(const x of input)for(const y of input){
  const early=mode==="early";
  const ordinary=twoCounter(mode,x,y);
  const w=Math.max(x,y).toString(2).length;
  assert.equal(ordinary.seed.data.length,early?32+17*(w+1):64+19*w);
  const expected=[[0,x,y]];
  if(!x)expected.push([2,0,y],[0,0,y],[2,0,y]);
  else if(!y)expected.push([1,x-1,0],[4,x-1,0]);
  else expected.push([1,x-1,y],[3,x-1,y-1],[5,x,y-1]);
  assert.deepEqual(ordinary.records.map(r=>[r.pc,r.x,r.y]),expected);
  for(const edit of early?["none","x"]:["none","x","y","xy"]){
    const s=twoCounter(mode,x,y,edit);
    assert.deepEqual(s.controls,[+(x===0),+(y>0)]);
    const a=+(x===0)^+edit.includes("x"),b=+(y>0)^+edit.includes("y");
    assert.deepEqual(s.sent,[a,b]);
    assert.deepEqual(s.hits,a||b?[]:[early?7:11]);
    if(edit!=="none"){
      assert.equal(s.records.length,2);
      assert.equal(s.read(s.turn,-10,70),ordinary.read(s.turn,-10,70));
    }
  }
}
for(const args of [["early",0,1,"xy"],["bad",0,1],["joint",1.5,0],["joint",-1,0],["joint",0,65536]])
  assert.throws(()=>twoCounter(...args));
console.log("Both counter encoders, source instructions, diagnostic edits and linked proof examples passed");
