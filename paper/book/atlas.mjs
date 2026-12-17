// Render the printed dictionary from the same seeds as the web dictionary.
// No screenshots, cached images or generated animation frames are inputs.
import {readFileSync,writeFileSync} from "node:fs";
import assert from "node:assert/strict";
import {terms,topics} from "../../docs/structure-terms.mjs";
import {labRun,sampleStructure} from "../../docs/structure-scenes.mjs";

const output=process.argv[2]??".";
const json=name=>JSON.parse(readFileSync(new URL("../../docs/"+name+".json",import.meta.url)));
const packets=json("packets");
const spec={packets,trit:packets.trit,latch:json("phase-latch"),four:json("clock4"),queues:json("queues")};
const tex=s=>s.replaceAll("−","$-$").replaceAll("’","'").replaceAll("–","--")
    .replaceAll("…","\\ldots{}").replaceAll("→","$\\to$").replaceAll("ε","$\\varepsilon$");
const contents=[],entries=[],lookup=new Map();
const cell=(b,marked)=>marked?(b==="1"?"D":"C"):(b==="1"?"B":"A");
let checked=0;

function render(term,page){
  const {tick,sites,id,name,meaning,watch}=term;
  const run=labRun(term.scene,spec,term);
  const frame=sampleStructure(term,run);
  // Keep the first named site in the center, including when further
  // sites used by the circuit are off the printed page.
  const left=sites[0]-8, first=Math.max(frame.first,tick-4);
  const last=Math.min(first+4,frame.last);
  const lines=[];
  let previous;
  for(let t=first;t<=last;t++){
    const row=frame.rows[t-frame.first].slice(left-frame.left,left-frame.left+17);
    assert.equal(row.length,17,id);
    if(previous)for(let x=1;x<16;x++){
      assert.equal(+row[x],+previous[x-1]^(+previous[x]|+previous[x+1]),id+" at "+t);
      checked++;
    }
    assert.equal(+row[8],+run.sim.cell(t,sites[0]),id);
    previous=row;
    const pixels=[...row].map((v,i)=>"\\px"+cell(v,sites.includes(left+i))).join("");
    lines.push("\\striprow{"+(tick===t?1:0)+"}{"+pixels+"}");
  }
  const desc=tex(watch).replaceAll("highlighted","marked");
  entries.push("\\termcard{"+id+"}{"+tex(name)+"}{"+tex(meaning)+"}{"+desc+"}"+
               "{"+sites[0]+"}{"+tick+"}{"+lines.join("%\n")+"}");
  assert(!lookup.has(name),name);
  lookup.set(name,page);
}

for(const [topic,title] of Object.entries(topics)){
  const items=terms.filter(t=>t.topic===topic);
  // Distribute entries evenly. A short final page should have room for
  // the same number of examples as its neighbors whenever possible.
  const count=Math.ceil(items.length/5);
  contents.push("\\entrylink{atlas-"+topic+"-1}{"+title+"}{"+items.length+"}");
  for(let page=1;page<=count;page++){
    const begin=Math.floor((page-1)*items.length/count),end=Math.floor(page*items.length/count);
    const key="atlas-"+topic+"-"+page;
    entries.push("\\atlaspage{"+key+"}{"+title+"}{"+page+"}{"+count+"}");
    for(const term of items.slice(begin,end))render(term,key);
    entries.push("\\finishatlas");
  }
}
assert.equal(lookup.size,terms.length);
const dictionary=[...lookup.entries()].sort(([a],[b])=>a.toLowerCase().localeCompare(b.toLowerCase(),"en"));
const idx=[];
for(let i=0;i<3;i++){
  const begin=Math.floor(i*dictionary.length/3),end=Math.floor((i+1)*dictionary.length/3);
  const group=dictionary.slice(begin,end);
  idx.push("\\indexpage{terms-"+(i+1)+"}{"+group[0][0]+"}{"+group.at(-1)[0]+"}");
  idx.push("\\begin{multicols}{2}");
  for(const [name,key] of group)idx.push("\\locator{"+key+"}{"+tex(name)+"}");
  idx.push("\\end{multicols}");
}
for(const [file,list] of [["atlas-contents",contents],["atlas-pages",entries],["atlas-index",idx]]){
  writeFileSync(output+"/"+file+".tex","% Generated from the website's structure examples.\n"+list.join("\n")+"\n");
}
console.log("Drew",terms.length,"physical samples and verified",checked,"interior updates.");
