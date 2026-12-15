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

// Independent transition table for the eight-label machine. Read all
// instructions, even on copies with a changed marker at a boundary.
const nextReturn=({pc,x,y})=>{
  const decX=(yes,no)=>x?[yes,x-1,y]:[no,0,y];
  const decY=(yes,no)=>y?[yes,x,y-1]:[no,x,0];
  switch(pc){
    case "first":return decX("second","last");
    case "second":return decY("first","bump");
    case "last":return ["halt",0,Math.max(0,y-1)];
    case "bump":return ["odd",x,y+1];
    case "odd":return decX("even","drain");
    case "even":return decX("bump","drain");
    case "drain":return decY("drain","halt");
  }
};
for(let x=0;x<=6;x++)for(let y=0;y<=6;y++){
  const d=x-y;
  const ordinary=512*x+(d<0?11:73);
  for(const edit of ["none",...(d>=2?["transfer"]:[]),...(d>0?["drain"]:[])]){
    const s=twoCounter("return",x,y,edit);
    assert.deepEqual(s.hits,[ordinary-(edit==="drain"?256*d:0)]);
    assert.equal(s.window(s.end),"1101");
    assert.equal(s.seed.start,-65-512*x-2048*y);
    assert.equal(s.seed.data.length,136+512*x+1024*6+2560*y);
    let next=["first",x,y];
    for(const record of s.records){
      if(record.t===s.flip?.[0]){
        if(edit==="transfer"){
          assert.deepEqual(next,["odd",d-1,1]);
          next=["odd",0,d];
          assert.equal(s.cell(record.t,276),0);
        }else{
          assert.deepEqual(next,["drain",0,Math.ceil(d/2)]);
          next=["drain",0,0];
          assert.equal(s.cell(record.t,-48),1);
          assert.equal(s.cell(record.t+1,-47),1);
        }
      }
      assert.deepEqual([record.pc,record.x,record.y],next);
      next=nextReturn(record);
    }
    assert.equal(next[0],"halt");
    assert.deepEqual(s.checkpoints,[...new Set(s.checkpoints)].sort((a,b)=>a-b));
  }
}
assert.throws(()=>twoCounter("return",7,0));
assert.throws(()=>twoCounter("return",1,0,"transfer"));
assert.throws(()=>twoCounter("return",1,1,"drain"));
console.log("Three two-counter circuits, source instructions, diagnostic edits and linked proof examples passed");
