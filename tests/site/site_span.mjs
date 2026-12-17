// Check every slider position. The two compilers evolve the reference
// independently, then compare their entire initial finite patches.
import {freeClock} from "../../docs/halt-free.mjs";
import {createHash} from "node:crypto";
import {spawnSync} from "node:child_process";
import assert from "node:assert/strict";

const digest=createHash("sha256");
for(let k=1006;k>=0;k--){
  const sim=freeClock({mode:"qchord",word:String(k),flip:false});
  const {first,port,lead}=sim.signal;
  assert.equal(port.reads.length,k+1);
  assert.equal(lead.first,11*k+5);
  assert.equal(lead.forecast,first);
  assert.equal(first,11*k+32);
  assert.equal(sim.seed.data.length,11*k+45);
  digest.update(sim.seed.data);
}
const native=spawnSync(process.env.PYTHON??"python3",["-c",`
import hashlib
from research.quick_stop.free_span.quick_stop_free_span import compile_many
from research.quick_stop.free.quick_stop_free import encode

h = hashlib.sha256()
for _, bits in compile_many(range(1007)):
    h.update(encode(bits).data.encode())
print(h.hexdigest())
`],{encoding:"utf8"});
assert.equal(native.status,0,native.stderr);
assert.equal(digest.digest("hex"),native.stdout.trim());
console.log("All 1,007 oscillator delays match the independent installer");
