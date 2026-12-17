// Keep the repository's plain-text dictionary and the lab in sync.
import fs from "node:fs";
import {topics,terms} from "../../docs/structure-terms.mjs";
import {researchPath} from "../../docs/research-links.mjs";
import {labRun} from "../../docs/structure-scenes.mjs";

const json=name=>JSON.parse(fs.readFileSync(new URL("../../docs/"+name+".json",import.meta.url)));
const packets=json("packets");
const model={packets,trit:packets.trit,latch:json("phase-latch"),four:json("clock4"),queues:json("queues")};
const home="https://rule30.computer/";
const guide=new URL("../../guide/structures.md",import.meta.url);
const lines=[
  "# Rule 30 structure dictionary",
  "",
  "[Search the interactive dictionary]("+home+"#structures) · [All circuits]("+home+"#circuits) · [Reading guide](../README.md#reading-guide)",
  "",
  "A **station** is a fixed place. A **relay** is the transfer that recreates a signal at the next station. In the relay example, the packet at site 123 is reconstructed at 82, then 41 and finally 0. Each trip takes 129 ticks. A quiet station can stay in place without ever relaying a signal.",
  "",
  "Choose an entry for a short simulation. The tick link opens the corresponding circuit. Every coordinate is a physical Rule 30 site. Each study spells out which inputs and backgrounds its proof covers.",
  "",
  "The distinction between an **external reader** and a **physical alarm** matters throughout. An outside reader can track moving addresses and recognize logical steps. A local alarm is produced by the orbit at a fixed place. Whether it signals exactly the desired event must be proved separately. In the [external test](../guide/universality.md) the reader constructs and verifies proposed histories. Universality in Rule 30 remains open.",
  "",
  Object.values(topics).map(name=>"["+name+"](#"+name.toLowerCase().replaceAll(" ","-")+")").join(" · "),
];
for(const [key,heading] of Object.entries(topics)){
  lines.push("","## "+heading,"","| Entry | What it does | What to watch |","| --- | --- | --- |");
  for(const item of terms.filter(t=>t.topic===key).sort((a,b)=>a.name.localeCompare(b.name,"en"))){
    const {id,name,scene,tick,meaning,watch,file}=item;
    const url=home+labRun(scene,model,item).url+"&t="+tick;
    lines.push("| ["+name+"]("+home+"#structures?term="+id+") | "+meaning+" [Study](../"+researchPath(file)+") | [Tick "+tick+"]("+url+") · "+watch+" |");
  }
}
const content=lines.join("\n")+"\n";
if(process.argv.includes("--check")){
  if(fs.readFileSync(guide,"utf8")!==content)throw Error("Run node scripts/site/structure-guide.mjs to refresh the dictionary");
}else fs.writeFileSync(guide,content);
