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
