import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {twoCounter} from "../../docs/two-counter-engine.mjs";
import {createHash} from "node:crypto";
import {foldEdits,foldOps} from "../../docs/two-counter-fold.mjs";
import {recoverY} from "../../docs/two-counter-beat.mjs";
import {nineOptions,nineDefault} from "../../docs/two-counter-nine.mjs";
import {counterGroups} from "../../docs/two-counter-notes.mjs";

// Detect wrong links as well as links missing a file or a line number.
for(const [,entries] of counterGroups){
  for(const [title,,[file,ref,,line],demo] of entries){
    const src=readFileSync(new URL("../../Rule30/"+file+".lean",import.meta.url),"utf8");
    const name=ref.split(".").at(-1);
    assert.match(src.split("\n")[line-1],new RegExp("^theorem (?:[\\w.]+\\.)?"+name+"\\b"),title);
    if(demo){
      const p=new URLSearchParams(demo.split("?")[1]);
      assert.equal(p.get("demo"),"counters");
      const s=twoCounter(p.get("mode"),+p.get("x"),+p.get("y"),p.get("edit")??"none",p.get("program")??undefined);
      const t=+p.get("t");
      if(s.mode==="nine")assert.ok(s.checkpoints.includes(t),title);
      else if(ref==="Serial.read")assert.equal(s.serial[t].hit,true,title);
      else if(ref==="Serial.first")assert.equal(s.serial[t].done,true,title);
      else if(ref==="Serial.edited"){
        const w=s.writes.find(w=>w.name===s.edit);
        assert.equal(t,w.returnTick,title);
        assert.equal(s.serial[t].gate,true,title);
        assert.equal(s.serial[t].b,1-w.sign,title);
      }else assert.deepEqual(s.hits,[t],title);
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
// Watch every tick of one site. Only an ordinary hit has an input inverse.
for(const x of [0,1,2,3,4,7,8,16,31])for(const y of [0,1,2,3,5,6,14,18,31]){
  for(const edit of ["none","pc","sign","pin"]){
    const s=twoCounter("beat",x,y,edit);
    const enabled=!(y%2)!==(edit==="pc"),plain=x===0&&!(y%2);
    const expected=edit==="pin"?!plain:edit==="sign"?x===1||(x===0&&!!(y%2)):enabled&&x===0;
    assert.equal(s.enable,+enabled);
    assert.equal(s.terminal,+expected);
    assert.equal(s.loss,expected?s.end:null);
    assert.equal(s.spatial,expected?s.end-1:null);
    assert.deepEqual(s.hits,expected?[s.end]:[]);
    assert.equal(s.decoded,plain&&edit==="none"?y:null);
    for(let t=0;t<s.end;t++)assert.equal(s.column[t],"01111011111"[t%11]);
    assert.equal(s.column[s.end],expected?"0":"1");
    assert.equal(s.window(0),"·0");
    const complete=["none","pc"].includes(edit);
    assert.equal(s.records.length,y+2+Number(complete));
    for(let t=0;t<=y;t++){
      const second=!!(t%2)!==(t===y&&edit==="pc");
      assert.deepEqual(s.records[t],{t,x,y:y-t,pc:second?"second":"first"});
    }
    assert.deepEqual(s.records[y+1],{t:y+1,x,y:0,pc:enabled?"test":"spin"});
    if(complete)assert.deepEqual(s.records.at(-1),{
      t:s.T+1,x:Math.max(0,x-Number(enabled)),y:0,pc:expected?"halt":"spin",
    });
    if(s.flip)assert.equal(s.cell(...s.flip),twoCounter("beat",x,y).cell(...s.flip));
    assert.deepEqual(s.checkpoints,[...new Set(s.checkpoints)].sort((a,b)=>a-b));
  }
}
assert.throws(()=>twoCounter("beat",32,0));
assert.throws(()=>twoCounter("beat",0,32));
assert.throws(()=>twoCounter("beat",0,0,"transfer"));
for(const t of [0,160,314,511,513])assert.throws(()=>recoverY(t));
assert.equal(recoverY(512),2);
// Compare every live probe and trigger against the opening digit cells.
function checkSerial(s){
  assert.equal(s.serial.length,s.T+2);
  assert.equal(s.serial.at(-1).done,true);
  const gates=s.serial.filter(a=>a.gate);
  assert.equal(gates.length,s.T/13+1);
  for(let i=0;i<s.serial.length;i++){
    const a=s.serial[i],site=s.station-9*Math.floor(i/13);
    assert.equal(a.j,i%13===0?site:site-11);
    assert.equal(a.b,s.cell(i,a.j));
    assert.equal(!!a.hit,i%13===12);
    if(a.hit){
      assert.match(a.window,/^[01]1[01]001$/);
      assert.equal(a.last,2*s.cell(i-12,site-18)+s.cell(i-12,site-13));
    }
  }
}
// Compare the full initial patch and continuous measurement with reference
// hashes from double_relay_fold.install and replay(...,extra=0).
const digest=s=>createHash("sha256").update(s).digest("hex").slice(0,18);
for(const [x,y,edit,seed,column,signs] of [
  [0,1,"none","4e2aef92bafeeb10ab","596db7f074d40068a6","1"],
  [3,9,"none","e4355f0d2518398c72","56d163b1d33d3a87d8","1001"],
  [3,9,"w1","e4355f0d2518398c72","fa24689c42a5bd902e","1110"],
  [9,9,"none","12c929954b713bd1b4","8d8cbec49e0c7cdbeb","10110"],
  [9,9,"w1","12c929954b713bd1b4","c77216378fc9fe4d63","11001"],
]){
  const s=twoCounter("fold",x,y,edit);
  assert.equal(digest(s.seed.data),seed);
  assert.equal(digest(s.column),column);
  assert.equal(s.writes.map(w=>w.sent).join(""),signs);
}
const parity=n=>n.toString(2).split("1").length%2===0;
const seen=new Set();
for(const [x,y] of [...Array.from({length:10},(_,i)=>[0,i]),[2,0],[1,2],[3,9]]){
  let baseline;
  for(const edit of foldEdits(x,y)){
    const s=twoCounter("fold",x,y,edit);
    checkSerial(s);
    if(edit==="none")baseline=s;
    const accept=(parity(x+(y>>2))!==parity(y%4))!==(edit!=="none");
    assert.equal(s.loss,accept?s.end:null);
    assert.equal(s.spatial,accept?s.end-1:null);
    assert.equal(s.records.at(-1).pc,accept?"halt":"spin");
    assert.equal(s.seed.data,baseline.seed.data);
    assert.deepEqual(s.checkpoints,[...new Set(s.checkpoints)].sort((a,b)=>a-b));
    for(const [i,w] of s.writes.entries()){
      const changed=s.flip&&w.t>=s.flip[0];
      assert.equal(w.sent,baseline.writes[i].sent^Number(!!changed));
      assert.equal(w.sign,s.cell(w.t,w.j));
      assert.equal(w.sent,s.cell(w.t+2,w.j-2));
      assert.equal(s.records[(w.t+2)/13].y,w.sent);
    }
    for(const [i,r] of s.records.entries()){
      assert.equal(r.t,13*i);
      seen.add(r.pc);
      const next=s.records[i+1];
      if(!next)continue;
      const op=foldOps[r.pc];
      const after=(v,k)=>op==="INC "+k?v+1:op==="DEC "+k?Math.max(0,v-1):v;
      assert.equal(next.x,after(r.x,"X"));
      assert.equal(next.y,after(r.y,"Y")^Number(s.flip?.[0]===r.t+11));
    }
    for(const t of [0,13,s.end-1,s.end,...s.checkpoints].reverse()){
      assert.equal(s.cell(t,2),Number(s.column[t]));
      if(!t)continue;
      const j=s.center(t);
      const [a,b,c]=[j-1,j,j+1].map(k=>s.cell(t-1,k)^Number(s.flips.get(t-1)===k));
      assert.equal(s.cell(t,j),a^(b|c));
    }
  }
}
assert.deepEqual([...seen].sort(),Object.keys(foldOps).sort());
assert.throws(()=>twoCounter("fold",10,0));
assert.throws(()=>twoCounter("fold",0,0,"w1"));
// Independent Python reference across every browser input and edit.
// For each double_relay_fixed.install(4*x+y,3), replay rank=0, extra=0.
// Hash compact JSON arrays in the order below, including the whole seed,
// site-2 trace, active instruction list and the three physical overwrites.
const reference=createHash("sha256");
for(let x=0;x<4;x++)for(let y=0;y<4;y++){
  for(const edit of ["none","w0","w1","w2"]){
    const s=twoCounter("fixed",x,y,edit);
    assert.equal(s.end,13899);
    assert.equal(s.T,741);
    checkSerial(s);
    assert.equal(s.records[0].x,x);
    assert.equal(s.records[0].y,y);
    assert.deepEqual(s.hits,parity(4*x+y)!==(edit!=="none")?[13899]:[]);
    assert.equal(s.records.at(-1).pc,s.hits.length?"halt":"spin");
    for(const w of s.writes){
      assert.equal(s.cell(w.open,w.site),w.input);
      assert.equal(s.cell(w.t,w.j),w.input^w.incoming);
      assert.equal(s.cell(w.returnTick,w.site),w.sent);
      assert.equal(w.returnTick-w.open,26);
    }
    reference.update(JSON.stringify([s.seed.data,s.column,
      s.records.map(({t,pc,x,y})=>[t,pc,x,y]),
      s.writes.map(w=>[w.open,w.site,w.input,w.incoming,w.sign,w.sent,w.active])]));
  }
}
assert.equal(reference.digest("hex"),"fb08afee0ad04c25a785af7c4e6caa3afd4f08ee217cd761e03a0b8cf24ba333");
assert.throws(()=>twoCounter("fixed",4,0));
assert.throws(()=>twoCounter("fixed",2,2,"w3"));
// Hash every physical program tape and decoded pair against the two_nine_port
// prefix and replay functions in x, y, operation, selector order.
const tritHash=createHash("sha256");
for(let x=0;x<3;x++)for(let y=0;y<3;y++){
  for(const op of Object.keys(nineOptions)){
    const s=twoCounter("nine",x,y,"none",op);
    assert.deepEqual(s.checkpoints,[0,39,598]);
    assert.deepEqual(s.records.map(r=>r.origin),[-18,-276]);
    assert.deepEqual(s.records[0].sites,[-14,-13,-10,-9]);
    tritHash.update(JSON.stringify([s.seed.data,s.records.map(r=>[r.x,r.y])]));
  }
  const s=twoCounter("nine",x,y);
  assert.equal(s.program,nineDefault);
  const origin=twoCounter("nine",0,0).seed;
  const diffs=[...s.seed.data].flatMap((a,i)=>a===origin.data[i]?[]:[i+s.seed.start]);
  assert.deepEqual(diffs,[2,5,7,4].filter((_,i)=>(x+4*y)>>i&1).sort((a,b)=>a-b));
  for(const r of [...s.records].reverse()){
    assert.equal(s.sample(r.t),r);
    assert.equal(s.sample(r.t-1).t,r.t===39?0:r.t-559);
    for(const j of r.sites){
      assert.equal(s.cell(r.t,j),s.cell(r.t-1,j-1)^(s.cell(r.t-1,j)|s.cell(r.t-1,j+1)));
    }
  }
}
assert.equal(tritHash.digest("hex"),"cd7ce807557b93636cdff856ad2bb4c2e76b7707a141fe2922d0673de138edaf");
assert.deepEqual(twoCounter("nine",2,0).records.map(r=>[r.x,r.y]),
  [[2,0],[1,1],[0,2],[0,0],[0,0],[0,1]]);
for(const p of ["","none","constructor","swap,",Array(9).fill("inc").join(",")])
  assert.throws(()=>twoCounter("nine",0,2,"none",p));
assert.throws(()=>twoCounter("nine",3,0));
assert.throws(()=>twoCounter("nine",0,1,"x"));
console.log("Seven two-counter circuits, source instructions, diagnostic edits and linked proof examples passed");
