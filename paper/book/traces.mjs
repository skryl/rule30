// The cover and the worked NAND example both use the tested browser engine.
import {program, PRINT, GATES} from "../../docs/engine.mjs";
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
import {loop} from "../../docs/loop-engine.mjs";
import {packet} from "../../docs/packet-engine.mjs";
import {programRun} from "../../docs/program-engine.mjs";
import assert from "node:assert/strict";

const spec=JSON.parse(readFileSync(new URL("../../docs/packets.json",import.meta.url)));
const lab=(mode,word,state)=>programRun(spec,{mode,word,state});
function strip(name,rows,{title="physical cells",end="result",labels=true,dy=6.7,axis="tick"}={}){
  const n=rows[0].raw.length;
  const dx=Math.min(7,90/n);
  const code=["\\begin{tikzpicture}[x=1mm,y=-1mm]",
    `\\node[lab,anchor=east] at (17,0) {${axis}};`,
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
import {storageRun} from "../../docs/storage-engine.mjs";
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

// Feedback on growing data. Each diagram comes from the circuit it links to.
const echo=trial("echo"),editedEcho=trial("echo",true);
assert.deepEqual(echo.routes.map(e=>e.next),["11","01","11","11"]);
assert.deepEqual(editedEcho.routes.map(e=>e.next),["11","11","10","00"]);
out("echo-table",echo.routes.map(({pair,q,table,next},k)=>
  [k,...[pair,q,table.slice(0,2),table.slice(2),next,editedEcho.routes[k].next].map(x=>"\\code{"+x+"}")].join(" & ")+"\\\\"));
strip("echo-strip",echo.events.filter(e=>e.raw.length===14).map(e=>({...e,value:e.label.slice(-2)})),
  {title:"14 cells at gate entry",end:"pair",dy:6});
const reader=trial("sensor"),rescan=storageRun(null,{mode:"sensor",state:0});
assert.deepEqual([reader.hits[0],rescan.hits[0]],[5228,379]);
const receivers=[reader,rescan].map((s,i)=>({tick:["latch","rescan"][i],site:"1",
  raw:s.visits.map(r=>r.q).join(""),taps:[s.visits.findIndex(r=>r.q)],value:s.hits.length}));
strip("sensor-strip",receivers,{axis:"mode",title:"20 decisions in time order",end:"hits",labels:true});
// The two row names replace the time column in this drawing.
const active=trial("couple"),inactive=trial("couple",true);
assert.deepEqual(active.oldTargets.map(e=>e.out),[1,0,0]);
assert.equal(sampleAt(inactive,468).value,"01");
strip("couple-strip",active.events.filter(e=>/^P/.test(e.id)).map(e=>({
  ...e,site:e.site-5,raw:active.read(e.tick,e.site-5,12),taps:[5,6]
})),{title:"twelve sites at contact",end:"XY",dy:6});
const edgeSeries=trial("boundary").edges;
assert.deepEqual(edgeSeries.slice(1,5).map(e=>e.j),[226,458,682,914]);
out("boundary-table",edgeSeries.slice(1,5).map(({n,j,reg},i)=>{
  const k=i+1,next=edgeSeries[k+1];
  return [k,84*k,n,j,reg,next.reg,next.j-j].join(" & ")+"\\\\";
}));
const initialWrite=trial("fresh");
assert.equal(initialWrite.rounds.map(e=>e.changed).join(""),"TYT");
assert.equal(trial("fresh",true).rounds.map(e=>e.changed).join(""),"YTY");
strip("fresh-strip",[168,281,307,424,537,563].map(t=>({...sampleAt(initialWrite,t),taps:[2]})),
  {title:"T Y X A",end:"A X Y T",dy:6.2});
const watched=trial("watch"),inverted=trial("watch",true);
assert.equal(watched.first,240);
assert.equal(inverted.locked,140);
assert.equal(watched.passes.find((e,i)=>e.byte!==inverted.passes[i].byte).t,124);
const reports=["882A2","88AA2"].map(word=>storageRun(null,{mode:"watch",word}));
assert.deepEqual(reports.map(s=>[s.first,s.locked]),[[null,72],[108,null]]);
for(const [tick,site,w,answers] of [[0,13,1,["0","1"]],[20,33,1,["0","1"]],[56,13,1,["1","0"]],[72,2,4,["1010","1011"]]])
  assert.deepEqual(reports.map(s=>s.read(tick,site,w)),answers);
const bytes=["\\begin{tikzpicture}[x=1mm,y=-1mm]"];
for(let r=0;r<4;r++){
  const y=r*7.5;
  bytes.push(`\\node[lab,anchor=east] at (15,${y}) {${60*r}};`);
  for(let j=0;j<15;j++){
    const x=17+j*9.15,n=r*15+j,{byte,marked}=watched.passes[n];
    const equal=watched.passes[j].byte===byte;
    const color=marked?"dOn":equal?"paper":"pOn";
    bytes.push(`\\fill[${color},rounded corners=.6pt] (${x},${y-3.25}) rectangle +(8.6,6.5);`,
      `\\node[lab] at (${x+4.3},${y}) {${byte}};`);
  }
}
bytes.push("\\end{tikzpicture}");
out("watch-bytes",bytes);

// Read both cells of the same 42-site payload before each new action.
{
  const machine=trial("dfa");
  const other=storageRun(null,{mode:"dfa",word:"00100"});
  const observations=machine.events.slice(1);
  assert.deepEqual(observations.map(e=>+e.value),[0,0,0,1,2,3,1]);
  assert.deepEqual(observations.map(e=>e.tick),Array.from({length:7},(_,i)=>150+3040*i));
  for(const [j,e] of observations.entries()){
    assert.equal(e.site,1056*(6-j)+1);
    assert.equal(e.value,String(+e.raw[3]+2*Number(e.raw[35])));
  }
  assert.equal(machine.cell(18390,4),1);
  assert.equal(other.cell(18390,4),0);
  strip("duet-strip",observations,{title:"42 physical cells",end:"state",labels:false,dy:6.2});
  const loop=trial("duetloop").duet.steps;
  const flip=trial("duetloop",true).duet.steps;
  assert.deepEqual(loop.slice(0,5).map(v=>v.state),[2,0,1,3,2]);
  assert.deepEqual(flip.slice(0,5).map(v=>v.state),[2,1,3,2,0]);
  out("duet-loop",loop.slice(0,5).map((v,j)=>
    [v.t,v.x,v.x+32,v.state,flip[j].state].join(" & ")+"\\\\"));
  assert.equal(trial("duetwatch").locked,16780);
  assert.equal(trial("duetwatch",true).first,16721);
  const gates=trial("duetgates");
  assert.deepEqual(gates.duet.steps.slice(1).map(v=>v.f),["0221","1302","1330"]);
}

const tablerow=values=>values.join(" & ")+"\\\\";
{
  const s=trial("frontnor"),bits="00101";
  out("front-nor",Array.from(bits,(ch,n)=>{
    const t=1943+1950*n,j=-513-518*n;
    const v=s.cell(t,j),b=s.cell(t,j-2),joined=s.cell(t+780,j-211),next=s.cell(t+1950,j-518);
    assert.equal(b,+ch);
    assert.equal(joined,v|b);
    assert.equal(next,1-joined);
    return tablerow([t,`$${j}$`,v,b,joined,next]);
  }));
  const pair=trial("travelpair").events.slice(1);
  assert.deepEqual(pair.map(r=>r.value),["11","01","10","11","01","10","11"]);
  assert(pair.every((r,i)=>r.site===-403*i&&r.raw.length===35&&r.tick===687+1560*i));
  strip("travel-strip",pair,{title:"pair and intervening cells",end:"XY",labels:false});
  const r=trial("speednand");
  out("speed-rounds",r.repeat.steps.map(({t,after,h,result},i)=>{
    const x=2-80*i,blocks=sampleAt(r,t+180).value;
    assert.equal(r.cell(t,x),h);
    assert.equal(r.cell(after,x-80),1-h);
    assert.equal(blocks,h?"≥2":"0");
    return tablerow([t,"$"+x+"$",h,h?"$\\ge2$":"0",result,after]);
  }));
  const vault=trial("vault"),flipped=trial("vault",true);
  const windows=vault.repeat.steps.slice(0,5).map(({t,h},i)=>{
    const e=sampleAt(vault,t),other=sampleAt(flipped,t);
    assert.equal(e.raw.slice(0,42),other.raw.slice(0,42));
    assert.equal(h,i%2);
    assert.equal(other.value.at(-1),String(h^Number(i>=2)));
    return {...e,value:h+" / "+other.value.at(-1)};
  });
  strip("vault-strip",windows,{title:"47 cells",end:"H / flip",dy:5.6,labels:false});
  const trip=trial("journey");
  for(const [t,x,b] of [[0,149,1],[4080,109,1],[6940,149,0],[12070,214,0],[15900,149,0]])
    assert.equal(trip.cell(t,x),b);
}
{
  const traces=[0,1].map(state=>storageRun(null,{mode:"lasting",state,word:"48"}));
  const lines=["\\begin{tikzpicture}[x=1mm,y=-1mm]"];
  ["bit 0","bit 1","read"].forEach((label,k)=>lines.push(`\\node[lab,anchor=east] at (14,${5*k}) {${label}};`));
  for(let k=0;k<48;k++){
    const [a,b]=traces.map(s=>s.cell(4+10*k,202+k));
    const x=15+2.86*k+Math.floor(k/12)*1.65;
    const kind=a===b?"paper":b?"dOn":"pOn",sign=a===b?"":b?"+":"$-$";
    [a,b,sign].forEach((value,i)=>{
      lines.push(`\\fill[${kind},rounded corners=.3pt] (${x},${5*i-2.25}) rectangle +(2.68,4.5);`,
        `\\node[font=\\ttfamily\\scriptsize] at (${x+1.34},${5*i}) {${value}};`);
    });
  }
  lines.push("\\end{tikzpicture}");
  out("phase-trace",lines);
}
{
  const rows=[0,1,2,3].map(state=>{
    const run=storageRun(null,{mode:"remote",state});
    const p=run.cell(544,510),q=run.cell(544,238),out=run.cell(3299,1);
    assert.equal(2*p+q,state);
    assert.equal(run.cell(35,1),p);
    assert.equal(run.cell(307,1),q);
    const gap=Array.from({length:10},(_,i)=>run.cell(579+272*i,1)).join("");
    assert.equal(gap,"0000000000");
    assert.equal(out,Number(p===q));
    return tablerow([p,q,`\\code{${gap}}`,out,out?"Equal":"Different"]);
  });
  out("record-xnor",rows);
  const drive=trial("drive");
  assert.deepEqual([drive.cell(5600,2),drive.cell(5600,10),drive.cell(5700,64),drive.cell(5700,100)],[1,0,1,0]);
  for(const word of ["Q","R"])
    assert.equal(storageRun(null,{mode:"drive",word,flip:true}).cell(6000,2),0);
  const path=trial("addressed"),change=trial("addressed",true);
  assert.equal(path.read(1917,-322,3),"001");
  for(const [i,t] of [3027,5367,7707].entries()){
    assert.equal(path.cell(t,-580-614*i),1-i%2);
    assert.equal(change.cell(t,-580-614*i),i%2);
  }
}
{
  const delays=[];
  for(const word of ["00","01","10","11"]){
    const s=storageRun(null,{mode:"cues",word});
    const [a,b]=Array.from(word,Number),[,first,next]=s.events;
    assert.equal(+first.value,a);
    assert.equal(+next.value,1-(a&b));
    delays.push(tablerow([a,b,first.tick,next.tick,next.tick-first.tick,next.value]));
  }
  out("cue-delays",delays);
  const a=trial("sampler"),b=trial("sampler",true);
  const points=[[30,7,"Initial state",1,1],[49,10,"First operand",1,1],[54,7,"Result before the edit",0,0],
    [84,7,"State for round two",0,1],[103,10,"Second operand",0,0],[108,7,"Second result",1,0],[138,9,"Restored copy",1,0]];
  out("sampler-check",points.map(([t,x,text,p,q])=>{
    assert.equal(a.cell(t,x),p);
    assert.equal(b.cell(t,x),q);
    return tablerow([t,x,text,p,q]);
  }));
  for(const [word,bits] of [["1/2","010101011"],["1/1","010111100"],["2/1","110111100"]]){
    const j=storageRun(null,{mode:"junction",word});
    assert.equal(j.read(4141,-1,9),bits);
    assert.equal(j.cell(4145,3),Number(word==="1/1"));
  }
  assert.equal(trial("fourpass").events.at(-1).value,"111111");
}

{
  const normal=trial("cascade"),alt=trial("cascade",true);
  const labels=["Records","Recovered","Next gate","Report"];
  const img=["\\begin{tikzpicture}[x=1mm,y=-1mm]"];
  labels.forEach((label,i)=>img.push(`\\node[lab] at (${45+31*i},0) {${label}};`));
  for(const [i,sim] of [normal,alt].entries()){
    const groups=labels.slice(0,3).map((_,k)=>sim.quad.stages.map(s=>s.values[k]).join(""));
    assert.deepEqual(groups,i?["0110","1010","0101"]:["1001","0101","1010"]);
    assert.deepEqual(sim.quad.hits,i?[]:[78336]);
    const y=8+9*i;
    img.push(`\\node[lab,anchor=east] at (29,${y}) {${i?"One flip":"Ordinary"}};`);
    groups.forEach((bits,j)=>Array.from(bits,(b,k)=>{
      const x=45+31*j+6.7*(k-1.5);
      img.push(`\\fill[${b==="1"?"dOn":"off"},rounded corners=.6pt] (${x-3.1},${y-3.2}) rectangle +(6.2,6.4);`,
        `\\node[lab,text=${b==="1"?"navy":"white"}] at (${x},${y}) {${b}};`);
    }));
    img.push(`\\node[lab] at (138,${y}) {${sim.quad.hits.length?"yes":"no"}};`);
  }
  img.push("\\end{tikzpicture}");
  out("quad-returns",img);
}

// Cross-check the worked rows on the two sides of each decision.
{
  for(const state of [0,1]){
    const {events,renew:r}=storageRun(null,{mode:"renew",state});
    assert.deepEqual(events.map(e=>e.tick),[0,7,8,9,16,24,2078,2079,2088,2089]);
    assert.deepEqual([0,1,2,3,261].map(i=>r.pair[i].slice(0,2)),state?
      [[129,130],[129,131],[130,131],[130,132],[259,261]]:
      [[129,130],[130,130],[130,131],[131,131],[260,260]]);
    assert.equal(r.answer,state?"00":"11");
    const c=storageRun(null,{mode:"balances",word:state?"3/4/6/5":"3/2/6/5"}).balances;
    assert.deepEqual([c.first,c.first+10,c.second,c.second+10],[1493,1503,3574,3584]);
    assert.deepEqual([c.nextU,c.nextV,c.answer],state?[5,5,"11"]:[6,4,"00"]);
    const d=storageRun(null,{mode:"deck",state});
    assert.deepEqual(d.events.slice(1,9).map(e=>e.tick),[8,11,104,208,220,312,324,416]);
    assert.equal(d.events.slice(1,9).map(e=>e.value).join(" "),state?"110 0 0 0 1 1 1 0":"010 1 1 0 0 0 1 1");
    assert.deepEqual(d.deck.reports,state?[312]:[832]);
  }
  assert.deepEqual(storageRun(null,{mode:"deck",word:"10/101/01"}).deck.reports,[]);
  const g=trial("gray").schedule[1].slice(0,5);
  assert.deepEqual(g.map(e=>e.t),[0,224,576,1056,1664]);
  assert.deepEqual(g.map(e=>e.result),["1/0","1/1","0/1","2/1","3/1"]);
  const {film,solved,index}=storageRun(null,{mode:"listen",word:"10110"}).listener;
  assert.equal(index,21);
  assert.equal(film.join(""),"010101010101111010001011001010100");
  assert.deepEqual(solved,[11,11,11,11,11]);
  out("receiver-trace",["\\def\\tracebits{"+film.join(",")+"}"]);
}

// Physical checks for the four new lab links. Sample both ordinary inputs
// and use a separate run for the single-bit comparison.
for(const state of [0,1]){
  const s=storageRun(null,{mode:"threegate",state});
  assert.equal(sampleAt(s,1316).raw,state?"111111000":"111111001");
  assert.equal(s.cell(1330,-189),state);
  const long=storageRun(null,{mode:"threegate",state,word:"101/16384"});
  assert.equal(long.cell(104076,-14867),state);
  const q=storageRun(null,{mode:"equity",flip:!!state});
  assert.equal(sampleAt(q,1081).value,"0");
  assert.equal(+sampleAt(q,1148).value,state);
  assert.equal(+sampleAt(q,3912).value,1-state);
  const a=storageRun(null,{mode:"sweepread",word:state?"5/6":"1/2"});
  assert.equal(a.cell(15904,15877),1-state);
  assert.equal(+sampleAt(a,31776).value,1-state);
  assert.equal(+sampleAt(a,33312).value,state);
  assert.deepEqual(a.schedule[1].map(x=>x.result),state?["1/6","1/7","0/7","8/7"]:["5/2","5/3","4/3","4/1"]);
  const b=storageRun(null,{mode:"tritloop",word:state?"2/2":"0/2"});
  assert.equal(b.cell(12512,12485),1-state);
  assert.equal(b.schedule[1][1].result,state?"1/2":"0/1");
}

// Compact flag panel and the continuous station in the halt chapters.
{
  for(const [word,launch,gap,bit] of [["-",33,15,1],["0000",74913,11,1],
      ["1000",74977,9,1],["0110",79521,11,0]]){
    const s=storageRun(null,{mode:"siren",word});
    assert.deepEqual(s.siren,{launch,heard:launch+32*gap,bit});
    for(let i=1;i<=gap;i++){
      const t=launch+32*i;
      assert.equal(s.read(t,t-24,23)==="0".repeat(22)+"1",i===gap);
    }
    assert.equal(s.cell(s.end,s.end-25),bit);
    assert.equal(s.cell(33,8),0);
  }
  for(const word of ["0","1"]){
    const s=storageRun(null,{mode:"stopcell",word});
    assert.equal(s.cell(0,183),+word);
    assert.equal(s.cell(264,69),1-Number(word));
    const bits=Array.from({length:486},(_,t)=>s.cell(t,0)).join("");
    assert.equal(bits.slice(474),word==="0"?"101101001110":"101101000101");
    const windows=[...bits.matchAll(/(?=10.{9}0)/g)];
    assert.deepEqual(windows.map(m=>m.index+11),word==="0"?[485]:[]);
  }
}

// Check the two kinds of return and the pulse between commands.
{
  const bell=storageRun(null,{mode:"bell",word:"1"});
  assert.deepEqual(bell.checkpoints,[0,1,64,65,800,1671968,1671969]);
  assert.deepEqual(bell.events.map(e=>e.value),["101","0","100","1","11","100","1"]);
  const silent=storageRun(null,{mode:"bell",word:"-"});
  assert.equal(silent.cell(97,106),1);
  for(const word of ["0","1"])for(const flip of [false,true]){
    const v=storageRun(null,{mode:"qcontact",word,flip});
    const hit=(word==="0")!==flip;
    assert.deepEqual([1600,3648,5696,5824].map(t=>v.cell(t,t+45502)),word==="1"?[1,0,1,0]:[0,1,0,1]);
    assert.equal(v.cell(134154,2),Number(hit));
    assert.equal(v.read(134155,0,2),hit?"01":"00");
    assert.equal(v.qcontact.first,hit?134155:null);
    assert.equal(v.qcontact.locked,hit?null:134214);
  }
  const q=storageRun(null,{mode:"tagqueue",word:"1",state:0});
  assert.deepEqual(q.tagqueue.steps.map(s=>s.end),[12544,80128,129280,522496]);
  const z=storageRun(null,{mode:"tagqueue",word:"10",state:1});
  assert.deepEqual(z.tagqueue.steps.map(s=>s.end),[65792,71936,121088,514304]);
  const step=z.tagqueue.steps[0];
  assert.equal(step.head.end,256);
  assert.equal(step.saved.length,31);
  for(const t of [256,65792])assert.equal(z.read(t,t-32,31),step.saved);
  for(const [last,word] of ["000","001"].entries()){
    const s=storageRun(null,{mode:"tagmark",word});
    for(const t of [32,4704])assert.equal(s.cell(t,t+119),1);
    const starts=s.tagmark.launches;
    assert.deepEqual(starts.map(e=>e.t),last?[0,96,4704,29280]:[0,96,1632,42592]);
    assert.deepEqual(starts.map(e=>e.triple),["101","011",last?"110":"111","000"]);
    assert.deepEqual(starts.map(e=>e.active),[0,0,last,0]);
  }
}
for(const flip of [false,true]){
  const w=storageRun(null,{mode:"walk",flip});
  assert.equal(sampleAt(w,120).value,"00");
  assert.equal(sampleAt(w,144).value,flip?"10":"01");
  const r=storageRun(null,{mode:"reclaim",flip});
  assert.equal(r.cell(141,167),+!flip);
  if(!flip)assert.deepEqual([46,50,92,141,142,184].map(t=>r.cell(t,t+26)),[0,1,1,1,0,0]);
}
for(const word of ["0","2"]){
  const s=storageRun(null,{mode:"slots",word});
  assert.equal(s.cell(50,76),0);
  assert.equal(s.cell(141,167),0);
  assert.deepEqual(s.slots.records.slice(0,2).map(r=>r.addr),[1,word==="0"?2:3]);
}
for(const state of [0,1])for(const c of [0,1]){
  const s=storageRun(null,{mode:"tide",word:"1/"+c+"101",state});
  assert.equal(s.tide.mark,-258);
  assert.equal(s.tide.first,67+state);
  assert.equal(s.tide.loss,state?0:1+c);
  assert.equal(s.read(67,0,2),String(1-state)+String(state|c));
}

// Same fifteen detector cells in a real contact and a false positive.
// All plotted cells are in the known upper cone of the common seed.
{
  const src=readFileSync(new URL("../../Rule30/WatchHeadCanalDockSeedWord.lean",import.meta.url),"utf8");
  const bits=BigInt(/^def seed : Nat := (0x[0-9a-f]+)$/m.exec(src)[1]);
  const diagram=["\\begin{tikzpicture}[x=2.67mm,y=-2.67mm]"];
  for(const [input,age,site,time,tag,left] of [["10",78,768,7090,6390507,0],["000",586,512,1022,1737451,31]]){
    diagram.push("\\node[font=\\small\\ttfamily,text=ink] at ("+(left+12)+",-2.3) {"+input+" / tick "+time+"};",
      "\\fill[navy,rounded corners=2pt] ("+(left-.65)+",-.65) rectangle +(25.1,11.1);");
    let v=bits;
    for(let t=0;t<=age+time;t++){
      const delta=site+6479-t;
      assert(delta>=0);
      const s=Number(v>>BigInt(delta)&0xffffffn);
      if(t>=age)assert.equal((s&32767)===1494,t===age+time);
      const y=t-age-time+9;
      if(y>=0)for(let j=0;j<24;j++){
        const hue=(y===9?(j<15?"d":"p"):"")+((s>>j)&1?"On":"Off");
        diagram.push("\\fill["+hue[0].toLowerCase()+hue.slice(1)+"] ("+(left+j)+","+y+") rectangle +(.84,.84);");
      }
      if(y===9)assert.equal(s>>1,tag);
      v^=(v>>1n)|(v>>2n);
    }
  }
  diagram.push("\\end{tikzpicture}");
  out("seedtwo-contact",diagram);
}

// Paired windows have one time direction and the same magnification.
// A highlight always colors the actual bit taken from the orbit.
function trialPair(key,n,h,panels) {
  const scale=(154/(2*n+6)).toFixed(3);
  const d=["\\begin{tikzpicture}[x="+scale+"mm,y=-"+scale+"mm]"];
  for (const [index,{title,cell,mark}] of panels.entries()){
    const u=(n+6)*index;
    d.push("\\node[font=\\small\\ttfamily,text=ink] at ("+(u+n/2-.1)+",-2.0) {"+title+"};",
      "\\fill[navy,rounded corners=2pt] ("+(u-.65)+",-.65) rectangle +("+(n+1.1)+","+(h+1.1)+");");
    for(let t=0;t<h;t++) for(let j=0;j<n;j++){
      const color=mark(t,j),bit=Number(cell(t,j));
      assert(bit===1||bit===0);
      const hue=color?color+(bit?"On":"Off"):(bit?"on":"off");
      d.push("\\fill["+hue+"] ("+(u+j)+","+t+") rectangle +(.84,.84);");
    }
  }
  d.push("\\end{tikzpicture}");
  out(key,d);
}
{
  const a=storageRun(null,{mode:"qduet",word:"11"});
  assert.deepEqual(a.signal.hits,[221,2936]);
  trialPair("duet-reports",21,9,a.signal.hits.map(end=>{
    assert.equal(a.read(end,292,13),"1011000100000");
    return {title:"11 / tick "+end,cell:(t,j)=>a.cell(end-8+t,288+j),
      mark:(t,j)=>t===8&&j>=4&&j<17?"d":""};
  }));
}

{
  // The 41 eastern Wire sites suffice for seven ordinary updates.
  const pass=(p,a,b)=>{
    let z=0x1d8e724ed38n | (BigInt(p)<<37n) | (BigInt(a)<<33n) | (BigInt(b)<<27n);
    const result=[];
    for(let t=0;t<8;t++){
      result.push(Array.from({length:25},(_,j)=>Number((z>>BigInt(21+j-t))&1n)));
      z^=z>>1n | z>>2n;
    }
    assert.deepEqual([23,36,39,40,44].map(j=>result[7][j-21]),[b,a,p&a,p^a,p]);
    return result;
  };
  for(let bits=0;bits<8;bits++)pass(bits&1,bits>>1&1,bits>>2);
  trialPair("wire-choices",25,8,[0,1].map(a=>{
    const off=pass(0,a,1),on=pass(1,a,1);
    assert.equal(on[7].filter((v,j)=>v!==off[7][j]).length,6-a);
    return {title:"p = 1 / tape "+a+"1",cell:(t,j)=>on[t][j],
      mark:(t,j)=>off[t][j]!==on[t][j]?"p":t===7&&[23,36].includes(j+21)?"d":""};
  }));
}
{
  const rowZero = trial("rpair");
  trialPair("moving-limits",29,23,["0","1"].map(word=>{
    const s=storageRun(null,{mode:"rpair",word});
    for(let t=0;t<=22;t++)assert.equal(s.cell(t,t+2),Number(word)^rowZero.cell(t,t+2));
    return {title:"Row "+word+" / phase "+s.signal.phase,cell:(t,j)=>s.cell(t,j),
      mark:(t,j)=>j===t+2?"p":j===t||j===t+1?"d":""};
  }));
  trialPair("acorn-choice",19,10,[false,true].map(flip=>{
    const s=storageRun(null,{mode:"racorn",word:"00",flip});
    assert.equal(s.read(42,-1,4),flip?"0110":"0111");
    return {title:flip?"Memory changed":"Ordinary run",cell:(t,j)=>s.cell(t+33,j-7),
      mark:(t,j)=>t===9&&j>=6&&j<10?"d":""};
  }));
}

// A pair of actual space-time windows for each oscillator. Time goes
// down and both windows use the same sites and absolute tick labels.
function clockPair(file,mode,site,date,rows){
  const fig=["\\begin{tikzpicture}[x=1mm,y=-1mm]"];
  for(const [i,[word,flip,title,expected]] of rows.entries()){
    const s=storageRun(null,{mode,word,flip}),col=s.signal.column;
    const period=col.lag??11;
    const trace=col.bits.slice(date-2*period+1,date+1).join("");
    assert.equal(trace,expected);
    assert.equal(col.first,expected[period-1]===expected.at(-1)?null:date);
    assert.equal(col.site??2,site);
    const base=1+i*80;
    fig.push("\\node[font=\\small\\bfseries,text=navy,anchor=west] at ("+base+",0) {"+title+"};");
    for(let j=0;j<period;j++){
      const t=date-period+1+j,x=base+18,y=5+j*3.85;
      fig.push("\\node[font=\\scriptsize\\ttfamily,text=ink,anchor=east] at ("+(x-1)+","+(y+1.7)+") {"+t+"};");
      for(let k=-6;k<=6;k++){
        const bit=s.cell(t,site+k);
        const shade=k?(bit?"on":"off"):(j===period-1?"d":"p")+(bit?"On":"Off");
        fig.push("\\fill["+shade+"] ("+(x+4.25*(k+6))+","+y+") rectangle +(3.93,3.54);");
        if(!k){
          assert.equal(bit,col.bits[t]);
          fig.push("\\node[font=\\scriptsize\\ttfamily,text="+(bit?"navy":"white")+"] at ("+(x+27.45)+","+(y+1.74)+") {"+bit+"};");
        }
      }
    }
  }
  fig.push("\\end{tikzpicture}");
  out(file,fig);
}
clockPair("empty-trace","qpocket",2,69592,[
  ["10",false,"10 / Queue exhausted","1111011110111110111100"],
  ["11",false,"11 / Writes continue","1111011110111110111101"]
]);
clockPair("third-trace","qbinary",3,1319,[
  ["0001",false,"0001 / Ordinary run","1010111110010101111101"],
  ["0001",true,"0001 / Edit at tick 157","1010111110010101111100"]
]);

const ordinary13="0110101111001".repeat(2);
const missing13=ordinary13.slice(0,-1)+"0";
clockPair("port-trace","qport",0,3431,[
  ["2/0",false,"Reference / Site 1085 is low",ordinary13],
  ["2/1",false,"One change / Site 1085 is high",missing13]
]);
clockPair("needle-trace","qneedle",0,1065,[
  ["10",false,"10 / A generated one arrives",missing13],
  ["10/3",true,"10 / Change the zero at tick 94",ordinary13]
]);

// Read a four-cell Rule 110 ring from the actual 16-cell Rule 30 packets.
import {ring110} from "../../docs/rule110.mjs";

const orbit=ring110({mode:"ring110",word:"0001"});
const ringPlot=[
  "\\begin{tikzpicture}[x=2.25mm,y=-2.25mm]",
  "\\fill[navy,rounded corners=3pt] (-.8,-.8) rectangle (32.6,21.65);",
  "\\node[anchor=west,text=graytext,font=\\small] at (35,-1.6) {Tick};",
  "\\node[anchor=west,text=graytext,font=\\small] at (42,-1.6) {Sites};",
  "\\node[anchor=west,text=graytext,font=\\small] at (52,-1.6) {Cells};",
  "\\node[anchor=west,text=graytext,font=\\small] at (60,-1.6) {Ring};"
];
const palette={on:[],off:[],dOn:[],dOff:[]};
for(let t=0;t<=20;t++){
  const e=orbit.events[t/5];
  if(e){
    assert.equal(e.tick,t);
    assert.equal(e.site,-3*t/5);
    assert.equal(e.value,["0001","0011","0111","1101","0111"][t/5]);
    const j=e.site+12, cells=orbit.read(t,j,4);
    assert.equal(e.raw.slice(-4),cells);
    const cols=[[35,t],[42,j+"--"+(j+3)],[52,"\\code{"+cells+"}"],[60,"\\textbf{\\code{"+e.value+"}}"]];
    for(const [x,str] of cols)ringPlot.push("\\node[anchor=west,text="+(x===60?"teal":"ink")+",font=\\small] at ("+x+","+(t+.5)+") {"+str+"};");
  }
  for(let x=0;x<32;x++){
    const j=x-14, selected=e&&j>=e.site+12&&j<e.site+16;
    const color=orbit.cell(t,j)?(selected?"dOn":"on"):(selected?"dOff":"off");
    palette[color].push("("+x+","+t+") rectangle +(.86,.86)");
  }
}
for(const [color,points] of Object.entries(palette)){
  for(let i=0;i<points.length;i+=16)ringPlot.push("\\fill["+color+"] "+points.slice(i,i+16).join(" ")+";");
}
ringPlot.push("\\end{tikzpicture}");
out("rule110-ring",ringPlot);
