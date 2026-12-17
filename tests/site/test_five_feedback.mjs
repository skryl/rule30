import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {registerSeed,replay,markup} from "../../docs/five-feedback.mjs";
import {traceWindow} from "../../docs/moving-reader.mjs";

const root=fileURLToPath(new URL("../../",import.meta.url));
const python=(...args)=>execFileSync(process.env.PYTHON||"python3",args,{cwd:root,encoding:"utf8"});
python("scripts/site/five-feedback.py","--check");
// Compare complete input and generated words to the independent Python FIFO.
// The browser counts commands from the seed, after the guard and its prefix.
const reference=JSON.parse(python("-c",`
import hashlib, json
from research.bobbin.shunt.bobbin_shunt import seed, execute, observe, parts, LOW, HIGH
def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()
def replay(pair):
    v = seed(pair)
    words = [digest(v)]
    t, v = len(v), execute(0, v, set())[0]
    events = []
    for n in range(4):
        words.append(digest(v))
        u = t+len(v)
        row, v = observe(parts(pair), n, t, v)
        events.append([t+LOW[row.stage], t+HIGH[row.stage],
                       row.high.writer, row.high.received])
        t = u
    return [words+[digest(v)], events]
print(json.dumps([replay(format(i, "02b")) for i in range(4)]))
`));
const rules=["10000","00100","01000","0","00110"];

// Rebuild the entire visible light cone directly from the tile digits at
// the 17-tick boundary. No calls to the moving frame's cell or raw lookup.
function cone(rom,p){
  const first=p.site-24-17-17*p.turn;
  let row=Array.from({length:83},(_,i)=>{
    const j=i+first,tile=Math.floor(j/26);
    const pattern=rom.data[tile]==="1"?0x2ca53f4:0x1ca53f4;
    return (pattern>>>(j-26*tile))&1;
  });
  const trace=traceWindow(rom,p);
  assert.equal(trace.start,17*p.turn);
  for(let t=0;t<=17;t++){
    assert.equal(trace.rows[t].join(""),row.slice(17-t,66-t).join(""));
    row=Array.from({length:row.length-2},(_,j)=>row[j]^(row[j+1]|row[j+2]));
  }
  assert.equal(trace.rows[p.phase][24],p.value);
  assert.equal(p.tick,trace.start+p.phase);
}
const examples=[];
for(const [i,pair] of ["00","01","10","11"].entries()){
  const r=replay(pair),[words,events]=reference[i];
  assert.equal(r.seed.length,53179);
  assert.deepEqual(r.starts,[0,53179,93847,134490,175060,215689,256357]);
  assert.equal(r.end,256356);
  assert.equal(r.starts[5]-r.starts[1],162510);
  assert.deepEqual(r.starts.slice(0,6).map(k=>createHash("sha256").update(r.at(k).data).digest("hex")),words);
  assert.deepEqual(r.sweeps.map(s=>s.events),events);
  for(const [j,s] of r.sweeps.entries()){
    const n=(i+j)%4;
    assert.equal(s.current,n.toString(2).padStart(2,"0"));
    assert.equal(s.next,((n+1)%4).toString(2).padStart(2,"0"));
    const [lo,hi,w,out]=s.events;
    assert.equal(r.at(hi).head+r.at(lo).head,s.current);
    for(const k of [lo,hi])assert.equal(r.at(k).phase,3);
    const writer=r.at(w);
    assert.equal(writer.append,s.packet);
    assert.equal(out,writer.tail+writer.append.indexOf("1"));
    assert.equal(r.at(out).head,"1");
    assert.equal(s.phase,[2,3,3,4][n]);
    assert.equal(r.at(out).append,rules[s.phase]);
    assert.equal(s.reply,rules[s.phase]);
    assert.equal(r.at(out-1).head,"0");
    assert.equal(r.at(out+1).head,"0");
  }
  for(const k of new Set([0,1,53178,r.end,...events.flat().flatMap(j=>[j-1,j,j+1])])){
    const q=r.at(k),{rom,list}=r.observe(k);
    assert.equal(q.head,String(list[0].value));
    assert.equal(q.phase,k%5);
    assert.equal(q.append,q.head==="1"?rules[q.phase]:"");
    assert.equal(list.slice(1).map(p=>p.value).join(""),q.append||"0".repeat(rules[q.phase].length));
    if(k<r.end)assert.equal(r.at(k+1).data,q.data.slice(1)+q.append);
    for(const p of list)cone(rom,p);
  }
  assert.throws(()=>r.at(-1),RangeError);
  assert.throws(()=>r.observe(r.end+1),RangeError);
  examples.push(r.sweeps[3]);
}
for(const s of ["","0","000","10x",null,1])assert.throws(()=>registerSeed(s),RangeError);
assert.deepEqual(examples.slice(1,3).map(s=>[...s.events.slice(2),s.packet,s.reply]),
  [[193637,234222,"01000","01000"],[193637,234223,"01000","0"]]);
const html=markup();
const ids=Array.from(html.matchAll(/ id="([^"]+)"/g),m=>m[1]);
assert.equal(new Set(ids).size,ids.length);
assert(ids.every(s=>s.startsWith("ff-")));
assert.doesNotMatch(html.replace(/<[^>]*>/g,""),/bobbin|shunt|[:;]/i);
console.log("Five rules · all 16 routes, complete queues, moving reads and Rule 30 cones passed");
