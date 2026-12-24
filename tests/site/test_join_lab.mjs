import assert from "node:assert/strict";
import {joinRun} from "../../docs/join-lab.mjs";

// Independent backward cones on the physical line. Look up each of
// the eight input triples in Wolfram's elementary rule number.
function replay(n,prepared,launch,data,meeting,gate,site,transfers){
  const run=joinRun(n,prepared),seed=0xde2d3d3bn;
  const memo=new Map();
  function cell(t,j){
    const key=t*4096+j;
    if(memo.has(key))return memo.get(key);
    let value;
    if(t===0){
      value=j>=0?Number(seed>>BigInt(j)&1n):
            (prepared&&j<=-8&&-8-j<data.length?Number(data[-8-j]):0);
    }else{
      const triple=4*cell(t-1,j-1)+2*cell(t-1,j)+cell(t-1,j+1);
      value=(30>>triple)&1;
    }
    memo.set(key,value);
    return value;
  }
  assert.equal(run.first,launch);
  assert.equal(run.joined,meeting);
  assert.equal(run.shared,gate);
  assert.equal(run.patch,prepared?data:"0".repeat(data.length));
  assert.equal(run.paths.length,n);
  assert.equal(run.frames.length,run.last-launch+1);
  const cursors=new Map();
  for(let t=launch;t<=run.last;t++){
    if(t<launch+n)cursors.set(t,{i:t-7,gates:0});
    const f=run.frames[t-launch];
    assert.equal(f.t,t);
    assert.equal(f.current.length,cursors.size);
    assert.equal(f.places,new Set([...cursors.values()].map(p=>p.i)).size);
    if(t>=launch+n-1)assert.equal(f.places===1,meeting!==null&&t>=meeting);
    for(const [start,p] of cursors){
      const i=p.i,guard=cell(t,i+1),a=cell(t,i-1),b=cell(t,i);
      const observed={t,start,site:i,guard,target:a,source:b,next:cell(t+1,i+guard),gates:p.gates};
      assert.deepEqual(f.current[start-launch],observed);
      assert.deepEqual(run.paths[start-launch][t-start],observed);
      if(t===gate){
        assert.equal(i,site);
        assert.equal(p.gates,transfers);
      }
      if(guard){
        assert.equal(cell(t+1,i),1-a);
        assert.equal(observed.next,1-b);
        p.i++;
      }else{
        assert.equal(observed.next,a^b);
        p.gates++;
      }
    }
  }
}
for(const [count,patch] of [[1,true],[8,"false"],[5,true],[4,0]])assert.throws(()=>joinRun(count,patch),RangeError);
replay(4,true,12,"11001111",26,27,10,10);
replay(4,false,12,"11001111",33,34,14,13);
replay(8,true,20,"11101110011111010110110000",60,61,26,28);
replay(8,false,20,"11101110011111010110110000",null,null);
