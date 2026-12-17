import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {templates, simulation, period, scan} from "../../docs/ping-engine.mjs";

const data=JSON.parse(readFileSync(new URL("../../docs/ping.json",import.meta.url)));
const table=templates(data);
// SHA-256 of every bit from two independent AVX-512 replays in scripts/site/ping-data.py.
for(const [word,count,hash] of [
  ["0",8,"5c055a71efe7a6ee15b985c250378c9ce0df556f763ebf0798ac736b3a829b1e"],
  ["101",14,"d3bf2d308c7a1d25922ae00140d40609b92876960b5bfaa59fb92eeb2ca2ea1e"]
]){
  const r=simulation(table,word);
  const ascii=Buffer.from(r.bits.subarray(0,count*period)).map(b=>48+b);
  assert.equal(createHash("sha256").update(ascii).digest("hex"),hash);
  assert.deepEqual(r.marks,word==="0"?[]:[1337,1369,1433]);
}
for(let x=2;x<32;x++)simulation(table,x.toString(2).slice(1));
const r=simulation(table,"1");
assert.deepEqual(r.onsets,[755333,1352217]);
assert.deepEqual(r.reports,[755333,904554,1352217]);
assert.deepEqual(r.marks,[761,793,857]);
assert.deepEqual(scan(r.bits.subarray(17)).reports,r.reports.map(t=>t-17));
assert.throws(()=>simulation(table,"x"));
assert.throws(()=>simulation(table,"1".repeat(13)));
