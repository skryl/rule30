// The choice of word depends only on the truth tables. A, B and C
// reach the command tape through separate unary encodings.
import {GATES} from "./engine.mjs";
import {grid,basis,marks} from "./stationary-layout.mjs";
import {compassWriteSeed,compassWriteWords} from "./compass_write.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const period=2634;
const unary=(m,x)=>m>>x&1;
const table=(g,a,b)=>g>>(a+2*b)&1;
// The lab numbers opcodes by A + 2B. The Lean table uses 2A + B.
const index=g=>(g&9)|((g&2)<<1)|((g&4)>>1);

export function settings({mode,word,state}){
  if(mode==="write"){
    const m=/^(\d{1,8})\/([01SI]{1,8})$/.exec(word);
    if(!m)throw Error("Use a starting word of up to eight decimal digits and 1–8 commands. Try 17/11SI.");
    return {y:+m[1],program:m[2],tag:""};
  }
  const pair=mode==="gatepair";
  if(!(pair?/^[0-9A-F]{2}$/:/^[0-9A-F]$/).test(word))
    throw Error(pair?"Choose two hexadecimal opcodes. Try 77 for two NAND gates.":"Choose a single hexadecimal opcode. Try 6 for XOR.");
  const [g,f]=Array.from(word,c=>parseInt(c,16));
  const [a,b,c]=Array.from(state.toString(2).padStart(pair?3:2,"0"),Number);
  if(!pair)return {g,a,b,y:compassWriteWords[index(g)],program:`${a}${b}S`,tag:"I"};
  const m=grid[index(g)][index(f)],y=basis[m&7][0];
  const program=`${unary(m>>3,a)}${unary(m>>5,b)}${m&128?"I":"S"}${unary(m>>8,c)}${m&1024?"I":"S"}`;
  return {g,f,a,b,c,y,program,tag:"SI"};
}

const names={"0":"Set zero","1":"Set one",S:"Sample",I:"Invert"};
const explain={
  "0":"Write zero regardless of the sample.",
  "1":"Write one regardless of the sample.",
  S:"Keep the bit computed from the changing word.",
  I:"Take the complement of the bit computed from the changing word."
};

function alarms(s,through,tag){
  const mask=marks[tag],start=297-mask.length,hits=[];
  // Compare the same fixed pattern on every tick, including the
  // intervals between readings. Most mismatches occur in two cells.
  for(let t=0;t<=through;t++){
    let j=0;
    while(j<mask.length&&s.cell(t,start+j)===Number(mask[j]))j++;
    if(j===mask.length)hits.push(t);
  }
  return hits;
}

export function writes(p){
  const config=settings(p),{y,program,tag,g,f,a,b,c}=config;
  const pair=p.mode==="gatepair",end=period*program.length;
  const edit=[pair?6221:953,296],seed=compassWriteSeed(y,program+tag);
  const sim=packedOrbit(seed,end,tag?297-marks[tag].length:-1681,640,p.flip?new Map([edit]):undefined);
  const events=[],steps=[],hits=tag?alarms(sim,end,tag):[];
  for(let i=0;i<program.length;i++){
    const t=i*period,k=i+1,cmd=program[i],set=Number(cmd==="1"||cmd==="0");
    const datum=Number(cmd==="1"||cmd==="I"),change=p.flip&&edit[0]===t+953;
    const code=point(sim,t,-657,2,[0,1],"P"+k,names[cmd],
      `${i?"":"The initial right word is "+y+". "}${explain[cmd]} The two highlighted bits carry the instruction in complemented form.`,"Command");
    check(code.raw===`${1-datum}${1-set}`);
    code.value=cmd;
    const pre=point(sim,t+952,295,3,[0,1,2],"G"+k,"Three cells before the write",
      "The left bit is the complement of the command’s data bit. The center chooses whether to force the value. The right bit comes from the evolving row.","Rule 30");
    check(pre.raw.slice(0,2)===`${1-datum}${set}`);
    const signal=1-Number(pre.raw[2]),value=sim.cell(t+953,296);
    check(value===(set?datum:signal^datum));
    const stored=value^Number(change);
    const last=k===program.length;
    let info=set?`This write stores ${value} regardless of the current sample.`:
      `The sample is ${signal}. ${datum?"Invert it":"Keep it"} to store ${value}.`;
    if(tag&&last)info+=value?" This is the only tick that matches the fixed detector.":" The detector stays silent throughout this run.";
    else if(tag&&value)info+=" The detector ignores this one because the next commands do not match its label.";
    if(change)info+=` After this sample, a copy changes the bit to ${stored}.`;
    const result=point(sim,t+953,296,1,[0],last&&tag?"Y":pair&&i===2?"X":"W"+k,
      tag&&last?"Read the final answer":pair&&i===2?"First gate result":pair&&i===3?"Write the new operand":"Write at site 296",
      info,tag&&last?"Answer":pair&&i===2?"First gate":"Write");
    const count=point(sim,t+1791,150,1,[0],"Z"+k,"Confirm the write",
      `The counter holds ${stored}. Its zero flag is the opposite bit at site 150. The same operation follows either outcome.`,"Zero flag");
    const reset=point(sim,t+1796,149,1,[0],"R"+k,"Restore the controller",
      "The count will return to one. The data continue evolving and the next command will use the same sites.","Reset");
    check(+count.raw===1-stored&&reset.raw==="1");
    steps.push({cmd,t,stored,value,signal});
    events.push(code,pre,result,count,reset);
  }
  const back=point(sim,end,197,5,[0,1,2,3,4],"↺","Return to the same counter",
    tag?`The remaining commands ${tag} mark the final result for a fixed detector. No further report can occur.`:
    "The finite program ends. The counter has returned and the detector stays silent after the program.","Marker");
  events.push(back);
  check(back.raw==="10001");
  if(tag){
    check(steps[2].value===table(g,a^Number(!pair&&p.flip),b));
    if(pair)check(steps[4].value===table(f,steps[2].stored,c));
    const last=steps.at(-1);
    check(hits.length===last.value&&(!hits.length||hits[0]===last.t+953));
  }
  return finish(sim,p,events,{span:114,edit,comparison:pair?11489:6221,
    writing:{...config,hits,steps}});
}

export function writePanel(s){
  const {y,program,tag,steps,g,f,a,b,c}=s.writing;
  const pair=s.mode==="gatepair";
  const truth=(num,x,z,k)=>{
    const name=GATES[num].name;
    return `<button class="write-gate" data-pass="${steps[k].t+953}">
      <span>${x}, ${z}</span><strong>${name}</strong><b>·</b></button>`;
  };
  const gates=tag?`<div class="write-diagram">${truth(g,"A "+a,"B "+b,2)}
    ${pair?`<i>→</i>${truth(f,"X","C "+c,4)}`:""}
    <span class="write-report"></span></div>`:"";
  return `<div class="row spread"><h3>Word <b>${y}</b></h3><span class="scan-status">${program}${tag?" · label "+tag:""}</span></div>
    ${gates}<div class="write-slots">${steps.map(({t,cmd},i)=>
      `<div><button data-pass="${t}" class="write-op">${cmd} · ${names[cmd]}</button>
       <button data-pass="${t+953}" title="Site 296 at tick ${t+953}">t ${t+953}<b>·</b></button></div>`).join("")}</div>
    <small>${tag?"Select a gate or instruction to jump to its cells. The detector ignores intermediate writes.":"Select a command to see how its two bits meet the current sample."}</small>`;
}

export function updateWriting(panel,s,t){
  const {steps,tag,hits}=s.writing;
  panel.querySelectorAll(".write-slots>div").forEach((el,i)=>{
    const q=steps[i],read=t>=q.t+953;
    const marker=read?q.value===q.stored?String(q.value):`${q.value}→${q.stored}`:"·";
    el.querySelector("b").textContent=marker;
    el.classList.toggle("here",t>=q.t&&t<q.t+period);
    el.classList.toggle("used",read);
  });
  if(!tag)return;
  panel.querySelectorAll(".write-gate").forEach((el,i)=>{
    const q=steps[2+2*i],read=t>=q.t+953;
    el.classList.toggle("used",read);
    el.querySelector("b").textContent=read?q.stored:"·";
    if(i)el.querySelector("span").textContent=`X ${t>=6221?steps[2].stored:"·"}, C ${s.writing.c}`;
  });
  const badge=panel.querySelector(".write-report");
  const hit=hits.length&&t>=hits[0];
  badge.textContent=hit?"Report · "+hits[0]:t>=steps.at(-1).t+953?"Silent":"Watching…";
  badge.classList.toggle("lit",!!hit);
}
