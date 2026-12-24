import assert from "node:assert/strict";
import {fanFirst,fanLast,fanoutStep,outlets,logicFirst,logicLast,logicOutlets,logicStep} from "../../docs/fanout-lab.mjs";

assert.equal(outlets.length,44);
assert.equal(fanFirst,2706);
assert.equal(fanLast,2738);
for(let i=1;i<outlets.length;i++)assert.ok(outlets[i]-outlets[i-1]>=4);
for(const pair of [[-1,fanFirst],[2,fanFirst],[0,fanFirst-1],[0,fanLast+1],[0,NaN],[0,2706.5]]){
  assert.throws(()=>fanoutStep(...pair),RangeError);
}

// An independent physical-space simulation, with both expanding edges.
// The extra padding keeps the two fixed boundaries unreachable.
function replay(sites,first,last,seed,read,verify){
  const offset=last+4;
  let row=new Uint8Array(2*offset+10),next=row.slice();
  for(const [j,d] of [...seed].entries())row[offset+j]=Number(d);
  for(let t=0;t<=last;t++){
    for(let i=1;i<next.length-1;i++)next[i]=row[i-1]^(row[i]|row[i+1]);
    if(t>=first){
      const {gates,ones}=read(t);
      assert.equal(gates.length,sites.length);
      let count=0;
      for(let i=0;i<gates.length;i++){
        const at=sites[i]-t-1,site=offset+at,triple=row.slice(site-1,site+2).join("");
        assert.deepEqual(gates[i],{ray:sites[i],site:at,triple,value:next[site]});
        count+=next[site];
        verify(t-first,triple,next[site]);
      }
      assert.equal(ones,count);
    }
    [row,next]=[next,row];
  }
}
for(const b of [0,1]){
  replay(outlets,fanFirst,fanLast,"11001000"+b,t=>fanoutStep(b,t),(d,word,v)=>{
    if(d%16)return;
    assert.equal(word,b?"111":"001");
    assert.equal(v,1-b);
  });
  for(const a of [0,1]){
    replay(logicOutlets,logicFirst,logicLast,"11010"+a+b,t=>logicStep(a,b,t),(d,word,v)=>{
      if(d%4)return;
      const expected=((1-a)&b)^((d/4)%2);
      assert.equal(word,expected?"001":"101");
      assert.equal(v,expected);
    });
  }
}
console.log("Verified six seeds and 3,788 receiver updates in physical coordinates");
