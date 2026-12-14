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
