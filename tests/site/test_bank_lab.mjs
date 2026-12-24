import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {bankStep,bankLast} from "../../docs/bank-lab.mjs";

// Generate independent rows from the reference clock. Shrink ordinary
// spatial cones in Python without the JavaScript simulator's packed seed.
const expected=spawnSync(process.env.PYTHON||"python3",["-c",`
from research.coupler.stripe_bank.coupler_stripe_bank_window import initial, sample
for q in range(2):
    for r in range(2):
        x = initial(q, r, pins=True)
        windows = []
        for t in range(96):
            windows.extend([(t, 116-t, 3), (t+1, 117-t, 1), (t+1, 119+t, 1)])
        print("".join(sample(x, windows, "python")[1]))
`],{encoding:"utf8"});
assert.equal(expected.status,0,expected.stderr);
const reference=expected.stdout.trim().split(/\s+/);
assert.equal(bankLast,95);
for(let q=0;q<=1;q++){
  for(let t=0;t<=bankLast;t++){
    const {cases,west,east}=bankStep(q,t);
    assert.equal(west,117-t);
    assert.equal(east,119+t);
    assert.equal(cases.length,2);
    assert.equal(cases[0].west!==cases[1].west,q===1||t<44);
    for(const {r,window,west,east} of cases){
      assert.equal(window+west+east,reference[2*q+r].slice(5*t,5*t+5));
      if(t===44)assert.equal(west,q&(1-r));
      assert.equal(east,r^((t+1)&1));
    }
  }
}
for(const pair of [[2,44],[0,-1],[1,96],[1,4.5]])assert.throws(()=>bankStep(...pair),RangeError);
console.log("Bank verified 384 moving windows, all western decisions and all eastern copies.");
