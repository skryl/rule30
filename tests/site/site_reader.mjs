import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {row,evolve} from "../../docs/engine.mjs";
import {memory,traceWindow,tagReader,counterReader} from "../../docs/moving-reader.mjs";
import {bobbin,example,source,examples} from "../../docs/bobbin-machine.mjs";
import {parse,programs,step} from "../../docs/universal-engine.mjs";
import {record,latchTable,clockGaps,listen} from "../../docs/track-engine.mjs";
import {contact} from "../../docs/contact.mjs";
import {alarmTrial,pulseTrain} from "../../docs/research-lab.mjs";

// Ordinary shrinking cones with both tails in the lab-frame convention.
// Verify every cell across every seam, over five complete periods.
const tile=b=>(b==="1"?0x2ca53f4:0x1ca53f4).toString(2).padStart(26,"0").split("").reverse().join("");
const romSeed=s=>row(Array.from(s,tile).join(""),0,Array.from(tile("0")).reverse().join(""),tile("0"));
for(const data of ["","0","1","001101001"]){
  const rom=memory(data),min=-53,max=data.length*26+131;
  const grid=evolve(romSeed(data),85,min,max);
  for(let t=0;t<=85;t++)for(let x=min;x<=max;x++)assert.equal(rom.cell(t,x),grid.cell(t,x));
}
function checkProbe(rom,p){
  const {rows,left,start}=traceWindow(rom,p);
  assert.equal(rows[p.phase][24],p.value);
  assert.equal(p.site,left+24);
  if(p.tick>350)return;
  const grid=evolve(romSeed(rom.data),start+17,left,left+48);
  for(let i=0;i<=17;i++)assert.equal(grid.read(start+i,left,49),rows[i].join(""));
}
for(const [id,,,word,,rules=bobbin] of examples){
  const f=source(word,rules,16000);
  for(const k of new Set([0,Math.min(2,f.end),Math.min(19,f.end),f.end-1,f.end])){
    const state=f.at(k),{rom,list}=f.reader.observe(k,state.data.length);
    checkProbe(rom,list[0]);
    if(state.head){
      assert.equal(String(list[0].value),state.head,id);
      assert.equal(list.slice(1).map(x=>x.value).join(""),state.head==="1"?state.append:"0".repeat(rules[state.phase].length));
    }
  }
}
const switched=tagReader("10",["010","10"],1);
assert.deepEqual(switched.advance(0),{head:"1",output:"10"});
assert.deepEqual(switched.advance(1),{head:"0",output:""});
assert.deepEqual(switched.advance(2),{head:"1",output:"10"});
assert.throws(()=>switched.advance(4));
for(const [,a,b,text] of [...Object.values(programs),["carry",2n**128n-1n,0,"INC A 1\nDEC A 9 5"],["zero",0,0,"DEC B 1 0\nSTOP"]]){
  const code=parse(text),reader=counterReader(code,BigInt(a),BigInt(b),32);
  let expected={a:BigInt(a),b:BigInt(b),pc:0};
  for(const [i,state] of reader.history.entries()){
    assert.deepEqual(state,expected);
    expected=step(code,state);
    const {rom,list}=reader.observe(i);
    for(const p of list)if(i===0||p.name==="Stop bit")checkProbe(rom,p);
    if(!expected){
      assert.equal(list.length,1);
      assert.equal(list[0].value,1);
      assert.equal(i,reader.history.length-1);
    }else{
      const target=list.filter(p=>p.name.startsWith("Jump bit")).reduce((a,p,j)=>a+p.value*2**j,0);
      assert.equal(target,expected.pc);
    }
  }
}

// Compare exact tick gaps, including the enormous power-of-two factor,
// to the independent Python calendar, with several resets mid-run.
const script=`from research.track.clock_repeat.track_clock_repeat import pulses,latch
import json
r = [latch("010").rules]
for word in ["00000","00100","11101"]:
    p = list(pulses("010",word,316))
    r.append([[str(getattr(p[i+1],key)-getattr(p[i],key)) for i in range(195,316)] for key in ("read","launch")])
print(json.dumps(r))`;
const [rules,...clocks]=JSON.parse(execFileSync(process.env.PYTHON||"python3",["-c",script]));
assert.deepEqual(latchTable(),rules);
for(const [i,word] of ["00000","00100","11101"].entries()){
  const f=source(record(word),rules);
  for(const read of [true,false]){
    const gaps=clockGaps(f,195,121,read);
    gaps.forEach((v,j)=>assert.equal(String(v),clocks[i][read?0:1][j],word+" gap "+(195+j)));
    const late=listen(gaps.slice(6,66));
    assert.equal(late.findIndex(g=>g.hit),i===0?59:-1);
    if(!i)for(let start=200;start<240;start++)assert(listen(clockGaps(f,start,60,read)).some(g=>g.hit));
  }
}
for(const pair of ["00","01","10","11"]){
  const train=pulseTrain(pair);
  assert.equal(train.slice(8),train.slice(0,8));
  assert.equal(train.replaceAll("0","").length,4);
  assert.equal(train.includes("11"),pair[0]!==pair[1]);
}
const failures=[];
for(let i=0;i<32;i++){
  const trial=alarmTrial(i),run=source(record(trial.word),rules,400);
  assert.equal(run.at(200).data.length,trial.length);
  if(!trial.agrees)failures.push(trial.word);
}
assert.deepEqual(failures,["01010","11001","11101"]);
const control=source(example("release10")[3]);
assert.equal(control.at(1161).data,"01000");
assert.equal(control.at(1171).data,"01000");
assert.equal(source(example("release00")[3]).end,919);
const {column,strip}=contact();
assert.equal(column.map(n=>n.toString(16)).join(""),"cb7a219f06d5384e");
assert.equal(strip.map(n=>n.toString(16)).join(""),"1fd62b3784ce59a0");
console.log("Ordinary tile cones, every program reader, 32 alarm trials, exact Queue dates and both gate scans passed");
