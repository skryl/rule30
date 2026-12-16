// Each entry chooses a time and absolute sites in an ordinary lab run.
// The preview and the linked player use the same program and the same seed.
import {program,experiment,PRINT} from "./engine.mjs";
import {experiments} from "./research.mjs";
import {storage,storageRun} from "./storage-engine.mjs";
import {growth} from "./growth-engine.mjs";
import {moving} from "./moving-engine.mjs";
import {loop} from "./loop-engine.mjs";
import {queue} from "./queue.mjs";
import {packet} from "./packet-engine.mjs";
import {twoCounter} from "./two-counter-engine.mjs";
import {modes,clockRun} from "./clock-engine.mjs";
import {programRun,programs} from "./program-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {scanSeed} from "./scan.mjs";
import {voteSeed} from "./vote.mjs";
import {hollySeed} from "./holly.mjs";
import {wheelSeed} from "./wheel.mjs";
import {fourSeed,tagSeed} from "./four-station.mjs";

const packets={
  trit:["swap12","merge","swap01","swap12","swap01"],
  cycle:Array(6).fill("inc"),bit:["set","hold","flip","flip","clear"],
  nand:["1","1","0","1","0","1"],
};
const has=(obj,k)=>Object.hasOwn(obj,k);
const circuit=(demo,params)=>"#circuits?"+new URLSearchParams({demo,...params});
export function labRun(scene,model,clip){
  const [mode,word]=scene.split(":");
  // For long orbits a preview needs only the past light cone of its
  // own window. Use precisely the same seed and edits as the full run.
  if(clip&&["scanmeter","vote","holly","wheel","station4","fourtag"].includes(mode)){
    const options={mode,word:word??growth[mode][1]};
    const scan=mode==="scanmeter"?scanSeed(options.word):null;
    const {initial,changes}=scan?{initial:scan.seed,changes:scan.edits}:mode==="vote"?voteSeed(options.word):mode==="wheel"?wheelSeed(options.word):
      mode==="station4"?fourSeed(options.word):mode==="fourtag"?tagSeed(options.word):
      {initial:hollySeed(options.word.replace("-",""))};
    const {left,width,last}=bounds(clip,Infinity);
    return {clip,url:circuit("growth",options),sim:packedOrbit(initial,last,left,left+width-1,changes)};
  }
  if(mode==="op")return {url:"#instructions?op="+word+"&ab=11",sim:program(word,"11")};
  if(mode==="print")return {url:"#simulator?code="+PRINT+"&ab=11",sim:program(PRINT,"11")};
  if(mode==="queue"){
    const p=model.queues.find(item=>item.n===2);
    return {url:circuit("queue",{n:2,bits:"111"}),sim:queue(p,"111")};
  }
  if(mode==="moving")return {url:circuit(mode,{mode:"counter",bits:"00",rounds:8}),sim:moving()};
  if(mode==="loop")return {url:circuit(mode,{bits:"001",rounds:8}),sim:loop()};
  if(mode==="counters")return {url:circuit(mode,{mode:"fixed",x:3,y:1}),sim:twoCounter("fixed",3,1)};
  if(mode==="packets")return {url:circuit(mode,{machine:word,state:0}),sim:packet(model.packets[word],0,packets[word])};
  if(has(experiments,mode)){
    const bits=word??experiments[mode].bits;
    return {url:circuit(mode,{bits}),sim:experiment(mode,bits)};
  }
  const family=has(growth,mode)?"growth":has(storage,mode)?"storage":
    has(modes,mode)?"clocks":has(programs,mode)?"programs":null;
  if(!family)throw Error("Missing simulation for "+scene);
  const run=family==="clocks"?clockRun:family==="programs"?programRun:storageRun;
  const options=word===undefined?{mode}:{mode,word};
  return {url:circuit(family,options),sim:run(model,options)};
}

function bounds(term,end){
  const {tick,sites,back=32}=term;
  const low=Math.min(...sites),high=Math.max(...sites);
  const first=Math.max(0,tick-back),last=tick===0?Math.min(end,24):tick;
  const width=Math.max(45,high-low+19,Math.ceil((last-first+1)*1.55));
  const left=Math.floor((low+high-width+1)/2);
  return {left,width,first,last};
}
export function sampleStructure(term,run){
  const {sim,url}=run;
  const {tick,sites}=term;
  const {left,width,first,last}=bounds(term,sim.end);
  const rows=Array.from({length:last-first+1},(_,i)=>sim.read(first+i,left,width));
  if(rows.some(r=>r.length!==width||/[^01]/.test(r))||tick>sim.end)throw Error("Invalid sample in "+term.id);
  return {first,last,left,width,rows,href:url+"&t="+tick,
    bits:t=>sites.map(x=>rows[t-first][x-left]).join("")};
}
