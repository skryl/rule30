import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {execute,parse,pass,programs,step,limit} from "../../docs/universal-engine.mjs";

const examples=Object.values(programs).map(([,a,b,program])=>execute(program,a,b));
examples.push(execute("INC A 3\nDEC B 4 5\nINC B 0\nDEC A 1 2\nSTOP","0","1"));
examples.push(execute("INC B 99999",0,0),execute("STOP",0,0));
const py=`import sys,json
from research.compass.abacus import compass_abacus as cm
tables=[]
for code in json.load(sys.stdin):
    tables.append(cm.compile_table([tuple(op) for op in code]).rules)
print(json.dumps(tables))`;
const tables=JSON.parse(execFileSync(process.env.PYTHON||"python3",["-c",py],
  {input:JSON.stringify(examples.map(r=>r.code))}));

for(const [j,{code,table,history}] of examples.entries()){
  assert.deepEqual(table.rules,tables[j]);
  assert.equal(table.P,24*(code.length+2));
  for(const state of history.slice(0,10)){
    const t=pass(table,state),target=step(code,state);
    if(t.limited)continue;
    let data=table.D.repeat(2**Number(state.a)*3**Number(state.b))+"10";
    let phase=table.loc(state.pc);
    assert.equal(t.split,data.length);
    for(let k=0;k<t.end;k++){
      assert(data.length);
      const append=data[0]==="1"?tables[j][phase]:"";
      const mark=data[0]==="1"&&phase===table.P-1;
      const rec=t.at(k);
      assert.equal(rec.phase,phase);
      assert.equal(rec.data,data);
      assert.equal(rec.append,append);
      assert.equal(rec.mark,mark);
      assert.equal(mark,!target&&k===t.end-1);
      data=data.slice(1)+append;
      phase=(phase+1)%table.P;
    }

    assert.equal(phase,target?table.loc(target.pc):0);
    assert.equal(data,target?table.D.repeat(2**Number(target.a)*3**Number(target.b))+"10":"");
    assert.equal(t.at(t.end).data,data);
  }
}
const ref=execute("DEC A 2 1\nINC B 0",1,0);
assert.deepEqual(ref.history.map(s=>pass(ref.table,s).end),[196,380,200,88]);
assert.deepEqual(examples[0].history.at(-1),{a:0n,b:3n,pc:2});
assert.deepEqual(examples[1].history.at(-1),{a:0n,b:4n,pc:3});
assert.deepEqual(examples[2].history.at(-1),{a:0n,b:2n,pc:3});
assert.equal(examples[3].history.length,limit+1);
assert.equal(examples[4].history.length,limit+1);
const huge=execute("INC A 0","9".repeat(64),"123");
assert.equal(huge.history.at(-1).a,10n**64n-1n+BigInt(limit));
assert(pass(huge.table,huge.history[0]).limited);
assert.throws(()=>execute("STOP","100","00b"));
assert.throws(()=>execute("INC B 1","9".repeat(65),0));
for(const invalid of ["","DEC B 0","INC C 0","DEC A 0 2 2","INC B -1","STOP 0","INC A 100000","STOP\n".repeat(129)])
  assert.throws(()=>parse(invalid));
