// Extended sweep of the public controls. Run from the repository root
// with node tests/site/site_port.mjs. The shorter CI replay is in site.mjs.
import {portClock} from "../../docs/halt-port.mjs";
import {createHash} from "node:crypto";
import {spawnSync} from "node:child_process";
import assert from "node:assert/strict";

const digest=createHash("sha256");
const clock=word=>portClock({mode:"qport",word,flip:false});
for(let m=0;m<=15;m++){
  const quiet=clock(m+"/0"),active=clock(m+"/1");
  assert.equal(quiet.signal.first,null);
  assert.equal(active.signal.first,77+1677*m);
  const diff=Array.from(quiet.seed.data,(b,i)=>b===active.seed.data[i]?0:i+1).filter(Boolean);
  assert.deepEqual(diff,[533*m+19]);
}
for(let k=0;k<=2048;k++){
  const sim=clock(String(k)),t=25+13*k;
  const {column,receiver}=sim.signal;
  assert.equal(column.first,t);
  assert.equal(column.pair,t);
  assert.equal(column.across,t);
  assert.equal(column.broken.tick,t);
  assert.equal(receiver.reads.length,k+1);
  assert.equal(sim.seed.data.length,t);
  digest.update(sim.seed.data);
}
const reference=spawnSync(process.env.PYTHON??"python3",["-c",`
from hashlib import sha256
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import at_date

digest = sha256()
for k in range(2049):
    digest.update(f"{at_date(k):0{25+13*k}b}"[::-1].encode())
print(digest.hexdigest())
`],{encoding:"utf8"});
assert.equal(reference.status,0,reference.stderr);
assert.equal(digest.digest("hex"),reference.stdout.trim());
console.log("All 2,049 period-13 delays and 16 remote pairs passed");
