// Independent checks of the observed bits, the width and the candidate.
import assert from "node:assert/strict";
import {evolve, photograph, trial} from "../../docs/snapshot.mjs";
const P=2**20, strobe=64*P;
const word=bits=>[...bits].reduceRight((v,b)=>2n*v+BigInt(b),0n);
const widthIndex=h=>[...h].reduceRight((s,b)=>s*8+4+2*Number(b),0);
function step(x){
  let y=0n;
  for(let i=0n;i<64n;i++){
    const low=Number((x>>i)&7n);
    // Input bits at j,j+1,j+2 become left, centre, right of F at j+1.
    const code=((low&1)<<2)|(low&2)|(low>>2);
    if((30>>code)&1)y|=1n<<i;
  }
  return y;
}
for(const start of [1n,1n<<31n,1n<<32n,1n<<63n,0x81328aceca987654n,0xffffffffffffffffn]){
  let s=start;
  for(let t=0;t<65;t++){
    assert.equal(evolve(start,t),s);
    s=step(s);
  }
}
const headers=new Set();
for(let i=0;i<3;i++){
  const d=trial(i);
  const header="1"+[...d.table].map(b=>(widthIndex(b)/2).toString(2).split("").reverse().join("")).join("")+"1";
  assert.equal(header,d.header);
  assert.equal(header.length,18);
  if(!headers.has(header)){
    // Bits 0..61 are rays -44..17. The rightmost change is at -44.
    const raw=word(header)<<44n;
    assert.equal(evolve(raw,1+strobe)^step(raw),1n);
    assert.equal(evolve(raw,strobe)^raw,1n);
    headers.add(header);
  }
  assert.equal(d.history,d.required+d.output);
  assert.equal(d.history,d.label.replace(/^0*1/,""));
  let q=d.required;
  for(const [j,b] of [...d.history].entries()){
    assert.equal(q[0],b);
    q=q.slice(1)+(b==="1"?d.table[j%8]:"");
  }
  assert.equal(q,"");
  const len=BigInt(d.label.length);
  assert.equal(d.e,16n*BigInt(P+1)*8n**len*word(d.label+"1"));
  assert.equal(d.exponent,16n*(d.e+1n));
  assert.equal(d.rank,widthIndex(d.required));
  assert(d.budget>=41);
  assert.equal(d.budget,BigInt(d.exponent+21n).toString(2).length-1);
  for(const input of [0,1]){
    const frames=[-1,0,1].map(delta=>photograph(i,input,delta));
    let state=word(frames[0].bits);
    for(const f of frames){
      assert.equal(f.bits.length,61);
      assert.equal(f.observed,f.bits.slice(0,41));
      assert.equal(f.bits.at(-1),"1");
      assert.equal(word(f.bits),state);
      assert.equal(f.minus,2*P*(1+d.rank)-20-2*f.delta);
      assert.equal(f.residue,(widthIndex(String(input))-d.rank-128+192)%64);
      assert.equal(f.accepted,f.delta===0&&String(input)===d.required);
      assert.equal(f.ones,[...f.observed].filter(b=>b==="1").length);
      state=step(state);
    }
  }
}
assert.equal(headers.size,2);
assert.equal(photograph(0,0).ones,7);
assert.throws(()=>photograph(0,1,2));
assert.throws(()=>photograph(1,-1));
console.log("Checked two 67,108,864-tick Rule 30 periods and all 18 displayed rows");
import {witness} from "../../docs/short-signals.mjs";
assert.deepEqual(witness("01101001101000"),{sample:"01101001101000",t:73,i:11});
assert.deepEqual(witness("110101010111111"),{sample:"110101010111111",t:199,i:90});
assert.throws(()=>witness("01"));
assert.throws(()=>witness("11".repeat(6)+"AB"));
for(const bits of [14,15]){
  let last=0;
  for(let value=0;value<2**bits;value++){
    const w=value.toString(2).padStart(bits,"0");
    const hit=witness(w);
    assert.equal(hit.sample,w);
    assert(hit.t+hit.i+bits<122880);
    last=Math.max(last,hit.t);
  }
  assert.equal(last,bits===14?491:739);
}
console.log("Replayed all 49,152 short signal witnesses");
