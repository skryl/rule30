import assert from "node:assert/strict";
import {markup,period,presets,replay,windowAt} from "../../docs/counter-feedback.mjs";

assert.equal(period,69537);
assert.match(markup(),/data-counter-feedback/);
assert.throws(()=>replay("unknown"));
assert.throws(()=>windowAt("bad"));
assert.throws(()=>windowAt("1190a770fe000")(7,25));

const expected={
  count:["00100110111011",6,"010110",[0,1,2,3,4],[208615,764911]],
  empty:["01101111",3,"1001",[2,3],[]],
  carry:["11111011",3,"01010110",[7,8],[347689]],
  small:["00100111",3,"1011",[0,1,2],[208615]],
  down:["0010",2,"0110",[1,0],[208615]],
  total:["01101110",4,"010110",["A = 1   B = 0","A = 0   B = 1","A = 0   B = 2"],[486763]],
  control:["01101111",3,"1001",["A = 1   B = 0","A = 0   B = 1"],[]],
  shared:["0010",2,"0110",["A = 1   B = 0","A = 0   B = 1","A = 0   B = 2"],[208615]],
  both:["0010",2,"100110",["A = 0   B = 0","A = 0   B = 1"],[208615]]
};
assert.deepEqual(presets.map(p=>p.key),Object.keys(expected));
for(const {key} of presets){
  const {frames,values,accepted,halt}=replay(key);
  const [raw,matched,pending,counters,peaks]=expected[key];
  assert.equal(frames.map(f=>f.pair).join(""),raw);
  assert.equal(accepted,matched);
  assert.equal(halt,["down","both","shared","total"].includes(key));
  assert.equal(frames.at(-1).after,pending);
  assert.deepEqual(values,counters.map(String));
  assert.deepEqual(frames.flatMap(f=>f.hit?[f.alarm]:[]),peaks);
  let q=1;
  for(const [i,f] of frames.entries()){
    for(const p of [f.data,f.flag]){
      assert.equal(p.q,q);
      assert.equal(p.feedback,1-q*p.raw);
      assert.equal(p.digit,q^p.raw);
      q=p.feedback;
      for(let t=1;t<=9;t++) for(let x=-20+t;x<=31-t;x++){
        const code=p.at(t-1,x-1)*4+p.at(t-1,x)*2+p.at(t-1,x+1);
        assert.equal(p.at(t,x),(30>>code)&1);
      }
    }
    assert.equal(f.data.tick,2*period*i);
    assert.equal(f.flag.tick,(2*i+1)*period);
    assert.equal(f.out,String(f.data.digit)+(f.flag.raw?"1":f.flag.q?"0":"110"));
    if(i) assert.equal(f.before,frames[i-1].after);
    assert.equal(f.ok,f.before.startsWith(f.pair));
    assert.equal(f.after,f.ok?f.before.slice(2)+f.out:f.before);
  }
}
const count=replay();
assert.deepEqual(count.sites,[12,13,14,15,16,17,18]);
assert.deepEqual(replay("empty").sites,[]);
assert.deepEqual(replay("small").sites,[8,11]);
assert.deepEqual(replay("carry").sites,[10]);
assert.deepEqual(count.frames.filter(f=>f.ok).map(f=>f.out),["10","0110","11","10","01","0110"]);
assert.deepEqual(count.frames.slice(0,-1).map(f=>f.after),["10","0110","1011","1110","1001","010110"]);
assert.equal(count.frames.at(-1).head,"01");
assert.equal(count.frames.at(-1).pair,"11");
assert.deepEqual(replay("total").sites,[30]);
assert.equal(replay("total").nextRaw,1);
assert.equal(replay("total").frames.at(-1).after[0],"0");
assert.deepEqual(replay("control").sites,[]);
for(let i=-20;i<=31;i++){
  const pin=replay("total").frames[0].data, blank=replay("control").frames[0].data;
  assert.equal(pin.at(0,i)!==blank.at(0,i),i===30);
}
