// The cover and the worked NAND example both use the tested browser engine.
import {program, PRINT, GATES} from "../docs/engine.mjs";
import {writeFileSync} from "node:fs";

const dir=process.argv[2]??".";
const print=program(PRINT,"11"), nand=program("7","11");
const out=(name,lines)=>writeFileSync(dir+"/"+name+".tex",lines.join("\n")+"\n");

const chart=["\\begin{tikzpicture}[x=1.65mm,y=-1.65mm]"];
const shades={on:[],off:[],pOn:[],pOff:[],dOn:[],dOff:[]};
for(let y=0;y<36;y++)for(let x=0;x<94;x++){
  const t=116+y, site=x-177, j=site+t;
  const k=j===-1||j===0?"p":j>=1&&j<=8?"d":"";
  const key=k?(k+(print.cell(t,site)?"On":"Off")):(print.cell(t,site)?"on":"off");
  shades[key].push("("+x+","+y+") rectangle +(.82,.82)");
}
chart.push("\\fill[navy,rounded corners=4pt] (-2,-2) rectangle (95.8,37.8);");
for(const [color,points] of Object.entries(shades)){
  for(let i=0;i<points.length;i+=17) chart.push("\\fill["+color+"] "+points.slice(i,i+17).join(" ")+";");
}
chart.push("\\end{tikzpicture}");
out("cover",chart);

const rows=["\\begin{tikzpicture}[x=7mm,y=-6.65mm]",
  "\\node[lab] at (-2.7,-.05) {tick};","\\node[lab] at (.95,-.05) {pair};",
  "\\node[lab] at (5.95,-.05) {eight physical data cells};",
  "\\node[lab,anchor=west] at (11.1,-.05) {command};"];
for(let t=0;t<=nand.end;t++){
  const line=nand.read(t,-1-t,10);
  rows.push("\\node[lab] at (-2.7,"+(t+1.4)+") {"+t+"};");
  for(let j=0;j<10;++j) {
    const bit=line[j],x=j+(j<2?0:0.6);
    const bg=(j<2?"p":"d")+(bit==="1"?"On":"Off");
    rows.push("\\fill["+bg+",rounded corners=1.4pt] ("+x+","+(t+1)+") rectangle +(.89,.84);");
    rows.push("\\node[font=\\small\\ttfamily,text="+(bit==="1"?"navy":"white")+"] at ("+(x+.44)+","+(t+1.42)+") {"+bit+"};");
  }
  rows.push("\\node[lab,anchor=west] at (11.1,"+(t+1.4)+") {"+(t===7?"read 00":"pulse "+nand.pulses[t])+"};");
}
rows.push("\\end{tikzpicture}");
out("nand",rows);

const table=print.code.match(/.{8}/g).map((code,i)=>{
  const bits=print.output.slice(8*i,8*i+8);
  const byte=String.fromCharCode(parseInt(bits,2));
  return String(i*8+1)+"--"+(i+1)*8+" & \\code{"+code+"} & "+print.ops[8*i+7].end+" & \\code{"+bits+"} & "+(byte===" "?"space":byte)+"\\\\";
});
out("bytes",table);
out("opcodes",GATES.map(({hex,name,pulses,aux,formula})=>{
  const math=formula.replaceAll("¬","\\neg ").replaceAll("⊕","\\oplus ").replaceAll("→","\\to ").replaceAll("∧","\\land ").replaceAll("∨","\\lor ");
  return "\\code{"+hex+"} & "+name+" & $"+math+"$ & $"+aux.replace("¬","\\neg ")+"$ & \\code{"+pulses+"} & "+pulses.length+"\\\\";
}));

// Each strip has columns for tick, first physical site and a short observation.
// Input words and highlighted bits come from the corresponding laboratory run.
import {readFileSync} from "node:fs";
import {loop} from "../docs/loop-engine.mjs";
import {packet} from "../docs/packet-engine.mjs";
import {programRun} from "../docs/program-engine.mjs";
import assert from "node:assert/strict";

const spec=JSON.parse(readFileSync(new URL("../docs/packets.json",import.meta.url)));
const lab=(mode,word,state)=>programRun(spec,{mode,word,state});
function strip(name,rows,{title="physical cells",end="result",labels=true,dy=6.7}={}){
  const n=rows[0].raw.length;
  const dx=Math.min(7,90/n);
  const code=["\\begin{tikzpicture}[x=1mm,y=-1mm]",
    "\\node[lab,anchor=east] at (17,0) {tick};",
    "\\node[lab,anchor=east] at (38,0) {site};",
    `\\node[lab,anchor=west] at (42,0) {${title}};`,
    `\\node[lab,anchor=west] at (${46+n*dx},0) {${end}};`];
  rows.forEach(({tick,site,raw,taps,value},i)=>{
    assert.equal(raw.length,n);
    const y=(i+1)*dy+.8;
    code.push(`\\node[lab,anchor=east] at (17,${y}) {${tick}};`,
      `\\node[lab,anchor=east] at (38,${y}) {${site}};`,
      `\\node[lab,anchor=west] at (${46+n*dx},${y}) {${value}};`);
    const h=dy-1;
    [...raw].forEach((b,k)=>{
      const x=43+k*dx, color=(taps.includes(k)?"d":"p")+(b==="1"?"On":"Off");
      code.push(`\\fill[${color},rounded corners=.7pt] (${x},${y-h/2}) rectangle +(${dx-.46},${h});`);
      if(labels)code.push(`\\node[font=\\scriptsize\\ttfamily,text=${b==="1"?"navy":"white"}] at (${x+(dx-.46)/2},${y}) {${b}};`);
    });
  });
  code.push("\\end{tikzpicture}");
  out(name,code);
}
const latch=loop("001",3);
strip("loop",latch.events.slice(0,8).map(e=>({
  ...e,site:-9,taps:[e.site+9],raw:latch.read(e.tick,-9,14),value:e.phase
})),{title:"sites -9 to 4",end:"action"});
const dfa=packet(spec.trit,0,["swap01","swap12","swap12","swap01","swap12"]);
strip("trit",dfa.events.map(e=>({...e,taps:[8],value:e.state})),{title:"register",end:"state"});
strip("pair",lab("paired","88",24).events,{title:"Z D C B A and the 43-cell program",labels:false,end:"DZ"});
strip("branch",lab("branch","XH",0).events,{title:"trit",end:"flag"});
const carry=lab("digits","8");
strip("ruler",carry.events.slice(1,9),{title:"20 cells left of the origin",end:"digit"});
assert.deepEqual(carry.distances,[0,1,3,5]);
const accumulator=lab("add","++",7);
out("adder",accumulator.events.slice(1).map(e=>{
  const code=e.taps.slice(0,3).map(j=>e.raw[j]).join("");
  return `${e.tick} & ${e.flag} & \\code{${code}} & ${e.value}\\\\`;
}));
out("product",["+--","+-+"].map((word,k)=>{
  const run=lab("product",word), e=run.events.at(-1);
  assert.equal(e.value,k);
  return `\\code{${word}} & ${run.seed.data.length} & ${e.tick} & \\code{${e.raw}} & ${e.value}\\\\`;
}));
const route=lab("chain","01");
out("chain",lab("chain","11").events.filter(e=>e.role==="Output").map((e,k)=>{
  const b=route.events[3+2*k];
  return [k,e.tick,e.site,e.value,b.tick,b.site,b.value].join(" & ")+"\\\\";
}));

// The memory panels expose the physical word, the first site and the actual
// offsets used by the reader. Keep the figures pinned to their worked seeds.
import {storageRun} from "../docs/storage-engine.mjs";
const recurring=storageRun(null,{mode:"seven",word:"11"}).events.slice(2,5);
assert.deepEqual(recurring.map(e=>[e.tick,e.site+e.taps[0],e.value]),
  [[6720,-2935,"1"],[6832,-2984,"1"],[6944,-3033,"1"]]);
strip("recurring",recurring,{title:"six cells",end:"AND"});
const sequence=storageRun(null,{mode:"sequence"}).events;
assert.equal(new Set(sequence.slice(0,16).map(e=>e.value)).size,16);
assert.equal(sequence[0].value,sequence[16].value);
strip("sequence",sequence.slice(0,5),{title:"nine cells",end:"ABCD"});
const fixed=storageRun(null,{mode:"alarm"}).events.slice(2,5);
assert.deepEqual(fixed.map(e=>[e.tick,e.site,e.raw]),
  [885,902,919].map(t=>[t,-6,"00101011"]));
strip("fixed",fixed,{title:"sites -6 to 1",end:"accept"});
const signed=storageRun(null,{mode:"signed",word:"-3"}).events.slice(0,5);
assert.deepEqual(signed.map(e=>[e.tick,Number(e.value)]),
  [[0,-3],[384,-2],[768,-1],[1152,0],[1536,1]]);
strip("signed",signed,{title:"register taps in green",end:"value"});

// Read the new figures from the browser's physical orbits. A change to an
// input packet or a checkpoint should fail the paper build at its source.
const trial=(mode,flip=false)=>storageRun(null,{mode,flip});
const sampleAt=(s,t)=>s.events.find(e=>e.tick===t);
const retained=trial("retain"),modified=trial("retain",true);
const retainedRows=[0,304,338,512,850,1024].map(t=>sampleAt(retained,t));
assert.deepEqual(retainedRows.map(e=>e.value),["100","000","010","010","111","111"]);
assert.deepEqual([512,620,850,1024].map(t=>sampleAt(modified,t).value),["000","100","100","100"]);
strip("kept",retainedRows,{title:"R T Y X A",end:"A X Y"});

const fused=trial("fuse");
const fusionRows=Array.from({length:6},(_,i)=>{
  const tick=286+i,site=tick-404,raw=fused.read(tick,site,9);
  const taps=i<4?[0,3,4]:[0];
  return {tick,site,raw,taps,value:taps.map(j=>raw[j]).join("")};
});
assert.deepEqual([0,1,3,5].map(i=>fusionRows[i].value),["000","111","011","0"]);
strip("fused",fusionRows,{title:"nine cells on moving paths",end:"taps"});
assert.deepEqual(trial("sweeps").slots.map(slot=>slot.map(e=>e.value).join("")),
  ["1001","0010","1101","0110"]);

const flow=trial("append"),rerouted=trial("append",true);
assert.deepEqual(flow.records.map(e=>e.value),["00","11","01","10","01","11","01"]);
assert.deepEqual([6547,7128,7451,7958,8374].map(t=>sampleAt(flow,t).value),["01","0","11","0","0"]);
assert.deepEqual([6547,7128,7451,7958,8374].map(t=>sampleAt(rerouted,t).value),["01","1","00","1","1"]);
const source=trial("capture");
assert.deepEqual(source.hits,[19266,19283,19300,19317]);
assert.deepEqual(source.events.slice(0,4).map(e=>e.value),["00","10","01","1"]);
strip("captured",source.events.slice(4),{title:"sites -6 to 1",end:"match"});
assert.deepEqual(trial("trip").hits,[3910,3927,3944,3961]);
assert.deepEqual(trial("marker",true).hits,[13500]);
assert.deepEqual(trial("balance").hits,[18873,18890,18907,18924]);

const scans=trial("grow").scans;
assert.equal(scans[0],"1023301");
assert.equal(scans[7],"33222123203121321221211212012133122");
const growth=["\\begin{tikzpicture}[x=1mm,y=-1mm]",
  "\\node[lab,anchor=west] at (0,-6) {pass};",
  "\\node[lab,anchor=west] at (18,-6) {digits in read order};"];
scans.forEach((line,n)=>{
  const y=5.9*n;
  growth.push(`\\node[lab] at (6,${y}) {${n}};`);
  [...line].forEach((d,i)=>{
    const x=18+i*3.92;
    const c=n&&i>=line.length-4?"pOn":i<4&&!n?"dOn":"paper";
    growth.push(`\\fill[${c},rounded corners=.55pt] (${x},${y-2.56}) rectangle +(3.68,5.12);`,
      `\\node[font=\\scriptsize\\ttfamily,text=navy] at (${x+1.84},${y}) {${d}};`);
  });
});
growth.push("\\end{tikzpicture}");
out("growing",growth);
const gate=trial("edge"),copy=trial("edge",true);
assert.deepEqual([12,17,22,27].map(t=>sampleAt(copy,t).value),["0","0","1","1"]);
strip("edge",gate.events.slice(1,7),{title:"pair",end:"high bit"});
