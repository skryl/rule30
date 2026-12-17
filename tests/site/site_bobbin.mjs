import {record,trackTable,trackRounds,reports,commandWindow,retryCone} from "../../docs/track-engine.mjs";
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {loopLogic,examples,positions,source,example,bobbin,eight,receiver,seenAt} from "../../docs/bobbin-machine.mjs";

for(const [id,, ,word,,rules=bobbin] of examples){
  const f=source(word,rules),m=rules.length;
  let data=word,q=word.length%m,highs=positions(0,word,m);
  for(let k=0;k<=Math.min(256,f.end);k++){
    const a=f.at(k);
    assert.equal(a.data,data,id);
    assert.equal(a.q,q);
    assert.deepEqual(a.residues,highs);
    if(!data.length)break;
    if(data[0]==="1"){
      const append=rules[highs.shift()];
      highs.push(...positions(q,append,m));
      q=(q+append.length)%m;
      data+=append;
    }
    data=data.slice(1);
  }
  for(const [k] of seenAt[id]??[])assert(k<=f.end);
}
const expected={x0:12,w:230,release00:919,nand00:23,nand01:28,nand10:33,xor01:1918,xor10:1974,a2:40,yyx:54};
for(const [id,, ,word,,rules] of examples){
  const f=source(word,rules);
  assert.equal(f.halted?f.end:null,expected[id]??null,id);
  if(id.startsWith("xor")){
    const [x,y]=id.slice(3).split("").map(Number);
    assert.equal(word.length,386);
    for(const [i,k] of seenAt[id].slice(0,3).map(([t],i)=>[i,t])){
      const a=f.at(k);
      assert.equal(a.head,"1");
      assert.equal(a.append,[x,y,1-x*y][i]?"00100":"10000");
    }
  }
}
assert.deepEqual(source("001000").cycle,[0,5]);
assert.deepEqual(source("01000").cycle,[0,10]);
assert.equal(source("").at(0).data,"");
assert.throws(()=>source("x"));
assert.throws(()=>source("1".repeat(513)));
assert.equal(source(example("a4")[3],eight).at(80).data,"0001".repeat(6));

const trials=examples.filter(e=>!e[5]).map(e=>e[3]).concat(["","0","1111111","10000111"]);
const script=`import json,sys
from research.forward_loom_bobbin.chain.forward_loom_bobbin_chain import tape
from research.flare.bobbin.flare_bobbin import install
words=json.load(sys.stdin)
assert words[9:13]==[tape(i//2,i%2) for i in range(4)]
print(json.dumps([vars(install(0,w)) for w in words]))`;
const seeds=JSON.parse(execFileSync(process.env.PYTHON||"python3",["-c",script],{input:JSON.stringify(trials)}));
for(const [i,w] of trials.entries())assert.deepEqual(receiver(w).sim.seed,seeds[i]);
for(const n of [0,1,13]){
  const x=receiver("010000",n),y=receiver("001000",n);
  assert.equal(x.alarm,1348+26*n);
  assert.equal(x.spatial,1349+26*n);
  assert.equal(y.alarm,null);
  assert.equal(y.spatial,null);
  assert.deepEqual(x.packets.filter(t=>t<=1292),[355,476,1081,1136,1292]);
  assert.deepEqual(y.packets,[]);
  assert.equal(x.sim.cell(0,41+13*n),0);
  assert.equal(y.sim.cell(0,41+13*n),1);
}
assert.equal(receiver("01000").alarm,402);

assert.equal(receiver(example("yyx")[3]).alarm,null);
assert.equal(receiver(example("fivex")[3]).alarm,105);
const five=source(example("fivex")[3]);
assert.equal(five.at(63).data,five.at(68).data);
for(const name of ["grow","collatz"]){
  const [,,,word,,rules]=example(name),run=source(word,rules);
  for(let n=word.length/8,k=0;k<=run.end;){
    assert.equal(run.at(k).data,"10000000".repeat(n));
    k+=16*n;
    n=n%2?(3*n+1)/2:name==="grow"?3*n/2:n/2;
  }
}


const logic=loopLogic();
assert.equal(logic.first.length,16);
for(let i=0;i<16;i++){
  const k=logic.first[i];
  assert(k<=773);
  for(let j=0;j<4;j++){
    assert.equal(+logic.runs[j].at(k).head,i>>j&1);
  }
}
assert.equal(logic.heads(357),"1110");
assert.equal(logic.heads(360),"0001");
assert.equal(logic.heads(364),"0110");
assert.deepEqual(logic.runs[0].cycle,[0,170]);
assert.equal(logic.runs[3].end,15195);
assert.equal(logic.runs[3].halted,true);

const trackCases=[];
for(const P of ["0","1","01","1011","1110001","1011010111110001"]){
  const rules=trackTable(P);
  for(const word of ["","0","1","110","0100011","1".repeat(21)]){
    const f=source(record(word),rules,2048);
    const rounds=trackRounds(P,f);
    for(const r of rounds.slice(0,3)){
      trackCases.push([P,r.half,r.word]);
      assert.equal(f.at(r.k).phase,r.half*4);
    }
    if(word==="1".repeat(21)&&P==="1011")assert.equal(f.end,1920);
    if(word==="0")assert.equal(f.end,40);
  }
}
const tracks=JSON.parse(execFileSync(process.env.PYTHON||"python3",["-c",
  `from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
import json,sys
print(json.dumps([[track(t).program.rules, track(t).replay(p,w)] for t,p,w in json.load(sys.stdin)]))`],
  {input:JSON.stringify(trackCases)}));
for(const [i,[P,p,w]] of trackCases.entries()){
  const [rules,[next,out]]=tracks[i];
  assert.deepEqual(trackTable(P),rules);
  assert.equal(next,p^(w.length%2));
  const bits=[...w].filter((_,k)=>k%2===p).join("");
  assert.equal(out,p?bits.replaceAll("1",P):bits);
}

for(const [w,hits] of [["00000",[170,180,190]],["00100",[]]]){
  const f=source(record(w),trackTable("00100"));
  assert.deepEqual(reports(f),hits);
  for(let k=0;k<f.end;k++){
    const probe=commandWindow(f,k);
    assert.equal(probe.hit,hits.includes(k));
    assert.deepEqual(probe.taps,[k-20,k-10,k].map(i=>i<0?"":f.at(i).head));
  }
  if(hits.length)assert.equal(f.end,200);
  else assert.deepEqual(f.cycle,[0,192]);
}
for(const P of ["1","0","00100","1011","1".repeat(16)]){
  const cone=retryCone(P);
  assert.deepEqual(cone.map((row,i)=>row.slice(2-i,6-i).join("")),["1010","0010","0110"]);
}
