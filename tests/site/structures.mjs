import {strict as assert} from "node:assert";
import {readFileSync,existsSync} from "node:fs";
import {terms,topics} from "../../docs/structure-terms.mjs";
import {researchPath} from "../../docs/research-links.mjs";
import {studies} from "../../docs/structure-studies.mjs";
import {labRun,sampleStructure,previewScales,previewWindow} from "../../docs/structure-scenes.mjs";

const json=name=>JSON.parse(readFileSync(new URL("../../docs/"+name+".json",import.meta.url)));
const packets=json("packets");
const spec={packets,trit:packets.trit,latch:json("phase-latch"),four:json("clock4"),queues:json("queues")};
const items=new Map(terms.map(t=>[t.id,t]));
assert.equal(items.size,terms.length);
assert.deepEqual(new Set(terms.map(t=>t.topic)),new Set(Object.keys(topics)));
const expected={
  "drain-packet":"111101","third-arrival":"0000","regenerated-flag":"0110","repeated-empty-signal":"0110",
  dyad:"101000100011111","four-input-pins":"0110","bobbin-record":"11010","nand-cascade":"1101",
  "rule-110-strip":"111","rule-110-ring":"1100","generated-enable":"000000001",
  "blank-packet":"000000000","moving-alarm":"0","pulse-marker":"0",
  "rule-110-window":"100","rule-110-emission":"1","center-out-scan":"1",
  "active-low-output":"0","paired-generations":"0","simultaneous-answers":"10",
  "returning-tag-head":"0","head-contact":"0","tail-admission":"0","reread-after-four-turns":"1",
  "tag-clock":"0","rivet-comparison":"00","extra-lap":"1","bare-clock-vote":"000",
  "priority-veto":"010","generated-relay":"1101101101010000","rivet-alarm":"000",
  "packet-exchange":"0101","early-copy":"0",cadence:"11",toggle:"0","rolling-history":"011",
  "scan-contact":"0",coupler:"100","meter-clock":"0","empty-command":"0",
  "stored-operand":"10","return-from-storage":"1",thirteen:"01","resumed-writer":"0010010100100",
  "majority-command":"0","operand-veto":"0","marked-issue":"11","fixed-input-board":"1010",
  "two-site-head":"00","recurring-pair":"00","prediction-vote":"0","independent-write-selectors":"11",
  "failed-correction":"0","cadence-alarm":"1",
  station:"01",relay:"1101101101010000",rondo:"0110",receiver:"0010",
  reel:"01",loopback:"11111",tap:"110","empty-marker":"01",
  triplet:"001","write-gate":"110","length-flag":"000","flag-limit":"11",
  "repetition-code":"101","corrected-packet":"1101101101010000","stop-packet":"0101",
  "thirteen-tick-comparison":"0","two-pending-pairs":"11","pair-feed":"01","write-enable":"111",
  "majority-transmitter":"1101101101010000","write-sum":"10","silent-set":"11100101111",
  "input-switch":"101",holly:"001","holly-gate":"101","missing-high":"0",
  wheel:"00","admission-pin":"01",child:"1",tripwire:"1","exit-branch":"000",
  beat:"100",forge:"01",inlet:"01",outlet:"01","second-generation":"11","forge-drive":"111010101",
  "clock-break":"1","diagnostic-copy":"0","spatial-pattern":"11011",
  "nand-queue":"110","vertical-pattern":"0"
};
for(const term of terms){
  const {id,scene,tick,sites,file}=term;
  assert.ok(existsSync(researchPath(file)),file);
  assert.ok(sites.length>0&&sites.every(Number.isInteger),id);
  const run=labRun(scene,spec),sample=sampleStructure(term,run);
  if(run.sim.holly||run.sim.wheel||run.sim.vote||run.sim.meter?.scan||run.sim.fourStation||run.sim.tagStation){
    const clipped=sampleStructure(term,labRun(scene,spec,term));
    assert.deepEqual(clipped.rows,sample.rows,id+" past light cone");
  }
  assert.ok(sample.first<=tick&&tick<=sample.last&&sample.last>sample.first,id);
  assert.match(sample.href,/^#(circuits|instructions|simulator)\?[^#]+&t=\d+$/);
  assert.equal(sample.bits(tick),sites.map(x=>run.sim.cell(tick,x)).join(""),id);
  if(Object.hasOwn(expected,id))assert.equal(sample.bits(tick),expected[id],id);
  for(const scale of previewScales){
    const probes=sites.flatMap(x=>[x-1,x,x+1]).map(x=>x-sample.left);
    const middle=Math.round((sample.first+sample.last)/2);
    for(const t of [sample.first,sample.first+1,middle,sample.last]){
      const view=previewWindow(sample,sites,t,scale);
      assert.ok(view.first<=Math.max(t-1,sample.first)&&t<=view.last,id);
      assert.deepEqual(view.rows,sample.rows.slice(view.first-sample.first,view.last-sample.first+1),id);
      assert.ok(probes.every(k=>view.xs.includes(k)),id+" probes visible at "+scale+"%");
      assert.ok(view.xs.every(k=>k===-1||k>=0&&k<sample.width),id);
      if(scale===100)assert.equal(view.rows.length,sample.rows.length,id);
    }
  }
  // Check the actual picture, independently of engine labels and dates.
  for(let j=1;j<sample.rows.length;j++){
    const [a,b]=[sample.rows[j-1],sample.rows[j]];
    for(let k=1;k+1<a.length;k++)assert.equal(+b[k],a[k-1]^(a[k]|a[k+1]),id);
  }
}
assert.equal(new Set(studies.map(([id])=>id)).size,studies.length);
for(const [file,title,url] of studies){
  assert.ok(existsSync(researchPath(file))&&title,file);
  if(url)assert.match(url,/^#(circuits|instructions|simulator)\?/);
}
console.log("Verified every visible interior Rule 30 update for "+terms.length+" entries and "+studies.length+" study links");
