// Each 272-bit block is the left controller at an instruction boundary.
// The initial row is solved backward once. Only ordinary Rule 30 follows.
import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const period=272;
const block=[
  0x0a1ff546e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // clear
  0x1d53b8c6e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // erase
  0x0837e874bea9c6d83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // and
  0xd9b49e2ae5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // keep
  0x2837e874bea9c6d83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // invert
  0x39b49e2ae5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // nand
  0x5ecf6346e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // imply
  0x6d53b8c6e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2n, // set
];
const addresses=[42, 65, 96, 122, 152, 214, 256, 278, 435, 510, 558, 594, 771, 835, 880, 917, 939, 1085, 1113, 1136, 1187, 1211, 1290, 1329, 1366, 1396, 1427, 1472, 1536, 1577, 1620, 1789, 1883, 1911, 2057, 2088, 2113, 2141, 2186, 2701];
const pair="67676666666666666666666344443334433363433433434334464344333434333463617";
const chain="67676666666666666666666733333333333333333333333333434443336444443333433333673333333333333333333333333333333333333434434443336434443433444336733333333333333333333333333333333333333333434434363334344333433344333336733333333333333333333333333333333333333333333333333333343444343464433443333617";

const opNames=["Clear","Erase","AND","Keep","Invert","NAND","Imply","Set"];
const expr=["0","P ∧ ¬D","P ∧ D","P","¬P","¬(P ∧ D)","P → D","1"];
const apply=(op,p,d)=>[0,p&(1-d),p&d,p,1-p,1-(p&d),(1-p)|d,1][op];
const rev=s=>[...s].reverse().join("");
const rec="67"+"6".repeat(13);
const archive=[
  [5992,7616,1625,15776,20136],
  [20136,22304,2169,33728,37816],
  [37816,40256,2441,51408,57400],
  [57400,60384,2985,75072,78072]
];
const prefixes=block.map(x=>{
  let c=0n,r=0n;
  for(let i=0n;i<272n;i++){
    c|=(x>>(271n-i)&1n)<<i;
    r|=(x>>(272n-i)&1n)<<i;
    x^=(x>>1n)|(x>>2n);
  }
  return [c,r];
});
const cache=new Map();
// Working leftward through the inverse equation, pack a time column
// in one integer. Stop beyond the widest view's dependency cone.
function controller(commands,cycles){
  const size=cycles+3,key=commands+"/"+size;
  if(cache.has(key))return cache.get(key);
  let a=0n,b=0n;
  for(let j=size-1;j>=0;j--){
    const [c,r]=prefixes[commands[j%commands.length]];
    a=(a<<272n)|c;
    b=(b<<272n)|r;
  }
  const bits=new Uint8Array(period*size);
  for(let j=bits.length-1;j>=0;j--){
    bits[j]=Number(a&1n);
    [a,b]=[(a>>1n)^(a|b),a];
  }
  const prefix=bits.join("");
  if(cache.size>=12)cache.delete(cache.keys().next().value);
  cache.set(key,prefix);
  return prefix;
}

function config(p){
  switch(p.mode){
    case "quadops":{
      const h=/^([0-7]{1,16})\/(\d{1,8})$/.exec(p.word);
      if(!h)throw Error("Use 1–16 commands numbered 0–7 and an initial decimal word. Try 01234567/19.");
      return {program:h[1],initial:BigInt(h[2]),prior:p.state,cycles:2*h[1].length};
    }
    case "quadlag":{
      if(!/^(?:[0-9]|[1-3][0-9])$/.test(p.word))throw Error("Choose an address index from 0 to 39.");
      return {program:"6",initial:19n,prior:1,cycles:90,watch:6,edit:[4080,addresses[+p.word]]};
    }
    case "quadrecall":{
      if(!/^[01]$/.test(p.word))throw Error("Use a single data bit, 0 or 1.");
      return {program:rec,initial:96162753576803048n+BigInt(p.word),prior:1,cycles:15,watch:6,edit:[544,537]};
    }
    default:{
      if(!/^[01]{2}$/.test(p.word))throw Error("Enter two input bits. Try 11.");
      const cascade=p.mode==="cascade";
      const program=cascade?chain:pair,edit=cascade?[7616,1625]:[1088,1081];
      return {program,initial:38548446007904456n+BigInt(+p.word[0]+2*p.word[1]),prior:1,cycles:program.length,
        watch:1,edit,canFlip:!cascade||p.word==="11"};
    }
  }
}

function observe(sim,op){
  if(op===undefined)return [];
  const pattern=rev(((block[op]>>238n)|(1n<<39n)).toString(2)),hits=[];
  for(let t=0;t<=sim.end;t++){
    let j=0;
    while(j<40&&sim.cell(t,j-33)===+pattern[j])j++;
    if(j===40)hits.push(t);
  }
  return hits;
}
export function quad(p){
  const cfg=config(p),{program,initial,prior,cycles,edit,watch,canFlip=true}=cfg;
  if(p.flip&&!canFlip)throw Error("Use 11 for the four-return comparison.");
  const west=controller(program,cycles),raw=(initial<<6n)|(BigInt(1-prior)<<5n);
  const seed=row(west+rev(raw.toString(2)),1-west.length);
  const end=period*cycles;
  const sim=packedOrbit(seed,end,-540,p.mode==="quadops"?720:3600,p.flip?new Map([edit]):undefined);
  const events=[],all=[],stages=[];
  const at=(...args)=>{
    const e=point(sim,...args);
    events.push(e);
    return e;
  };
  const one=(t,x,id,title,info,role)=>at(t,x,1,[0],id,title,info,role);
  for(let i=0;i<=cycles;i++){
    const t=i*period,flag=1-sim.cell(t,6),datum=sim.cell(t,7),op=+program[i%program.length];
    const bit=t<end?sim.cell(t+8,1):undefined;
    if(i===0)check(flag===prior);
    if(t<end)check(bit===apply(op,flag,datum));
    if(i)check(flag===all.at(-1).bit);
    all.push({i,t,op,flag,datum,bit});
  }
  const hits=observe(sim,watch);
  if(watch!==undefined)
    check(hits.join()===all.filter(step=>step.op===watch&&!step.flag).map(s=>s.t).join());

  function gate(i,name){
    const {t,op,flag,datum,bit}=all[i];
    const read=at(t,6,2,[0,1],"P"+i,opNames[op]+" · "+expr[op],
      `Site 6 holds the opposite of the flag P = ${flag}. The next cell supplies D = ${datum}. Both come from the running row.`,"Flag · data");
    read.value=String(flag)+datum;
    one(t+8,1,"Y"+i,name||opNames[op]+" returns "+bit,
      `Instruction ${i} writes ${bit}. Its complement will reach site 6 in 264 more ticks to supply the next flag.`,"Answer");
  }
  let comparison=end;
  if(p.mode==="quadops"){
    for(let i=0;i<cycles;i++)gate(i);
  }else if(p.mode==="quadlag"){
    const t=period*(16+Number(p.word));
    comparison=t;
    gate(0);
    one(4080,edit[1],"W","A one outside the input",
      `The original word ended at site 11. Now site ${edit[1]} holds one. ${p.flip?"This copy clears it after the sample.":"Try changing just this cell."}`,"Record");
    one(t,7,"D","Observe site 7",
      `This is the first read changed by clearing the chosen record. The corresponding flag will reach the detector at tick ${t+period}.`,"Recovered");
    one(t+8,1,"Y","Copy the read into the flag",
      "The previous flag was one. Implication therefore copies the new input.","Answer");
    one(t+period,6,"P","A new flag arrives",
      "The detector recognizes an implication with a false flag. Site 6 stores the complement of the flag.","Site 6");
    if(!p.flip)one(24208,6,"Hit","First report","On the original row, the first false flag reaches the detector now.","Site 6");
    check(hits[0]===(p.flip?t+period:24208));
  }else if(p.mode==="quadrecall"){
    gate(0,"Read the first bit");
    gate(1,"Reset to one");
    one(544,537,"W","A record survives the reset",
      "The old answer survives in complemented form, outside the initial data. The comparison flips only this record.","Stored bit");
    gate(14,"Recall after twelve intervening reads");
    comparison=3816;
  }else{
    gate(0,"Read p");gate(2,"Read q");
    one(1088,p.mode==="cascade"?537:1081,"W","Both inputs have been stored",
      "Two resets have left the flag at one. The first input lives at site 1,081 and the second at 537. Both sites started blank.","Record");

    if(p.mode==="quadpair"){
      const ps=[22,36,51,66,68],names=["NAND(p, q)","p implies q","p OR q","q implies p","NAND again"];
      ps.forEach((n,i)=>{
        gate(n,names[i]);
        const g=all[n],time=g.t+8;
        stages.push({title:names[i],times:[g.t,time],values:[g.datum,g.bit]});
      });
      comparison=5992;
    }else{
      gate(22,"First joint answer");
      archive.forEach(([issue,w,x,t,u],i)=>{
        const record=sim.cell(w,x),stored=record^Number(p.flip&&i===0);
        const data=sim.cell(t,7),answer=sim.cell(u,1);
        check(data===sim.cell(t+8,1)&&data===(sim.cell(issue,1)^Number(p.flip&&i===0)));
        const info=`The answer at tick ${issue} is stored ${i<2?"in complemented form ":""}at site ${x}. ${i===0&&p.flip?"The copy now clears this one site.":"The flag has reset to one."}`;
        one(w,x,"W"+(i+1),"Write record "+(i+1),info,"Stored");
        one(t,7,"R"+(i+1),"Recover record "+(i+1),
          `The data cell at site 7 now holds ${data}. It reaches the gate in eight ticks.`,"Recovered");
        one(t+8,1,"L"+(i+1),"Load the flag",
          "Subsequent keep and invert commands take this bit to the next implication.","Reload");
        gate((u-8)/period,"Compute the next answer");
        stages.push({title:"Site "+x,times:[w,t,u],values:[stored,data,answer]});
      });
      comparison=78072;
      if(p.word==="11")check(hits.join()===(p.flip?"":"78336"));
    }
    const t=end-544;
    one(t,6,"?","Check for a report",
      hits.includes(t)?"The 40-site detector matches the erase command and zero flag.":
      "The 40-site pattern differs. The next cycle will run on the entire changing register.","Detector input");
  }
  const back=one(end,6,"↺","The controller returns",
    "The flag at the next instruction is the complement of site 6. The growing register remains in place for another pass.","Flag");
  back.value=String(all.at(-1).flag);
  return finish(sim,p,events,{span:108,canFlip,edit,comparison,
    quad:{...cfg,all,hits,stages}});
}

export function quadPanel(s){
  const {program,all,stages}=s.quad;
  const cascade=s.mode==="cascade",basic=s.mode==="quadops";
  const title=cascade?"Four stored returns":s.mode==="quadpair"?"Combine two old bits":
    s.mode==="quadlag"?"Choose one of 40 records":basic?"Two passes through the program":"Keep a bit after reset";
  const chip=(x,row,col)=>`<button data-pass="${x}" class="quad-read" data-rc="${row}/${col}">${
    (cascade?["Write","Read","Gate"]:["Read","Gate"])[col]}<b>·</b></button>`;
  const steps=stages.length?`<div class="write-slots quad-steps">${stages.map(({title,times},i)=>
    `<div><button class="write-op" data-pass="${times[0]}">${title}</button>${times.map((x,k)=>chip(x,i,k)).join("")}</div>`).join("")}</div>`:
    `<div class="duet-line quad-list">${(basic?all.slice(0,program.length):s.events).map((v,i)=>
      `<button data-pass="${basic?v.t+8:v.tick}" title="Jump to tick ${basic?v.t+8:v.tick}">
      <span>${basic?i+" · "+opNames[v.op]:v.id}</span><b>·</b></button>`).join("")}</div>`;
  return `<div class="row spread"><h3>${title}</h3><span class="scan-status quad-alarm"></span></div>
    ${steps}<div class="duet-status"><div class="duet-rule"></div><span class="scan-status quad-time"></span></div>
    <small>${basic?"P is the preceding result and D is the bit at site 7. Select a command to jump to its first answer.":
    cascade?"Select a write, read or gate. The first two writes store the opposite bit. The last two store the answer directly.":
    "Site 6 holds the complement of P. Site 7 supplies D. At the next boundary the answer at site 1 becomes P."}</small>`;
}

export function updateQuad(panel,s,t){
  const {all,hits,stages,program,cycles}=s.quad;
  const n=Math.floor(t/period),g=all[n],event=s.index(t),ready=t>=g.t+8;
  const alarm=panel.querySelector(".quad-alarm"),basic=s.mode==="quadops";
  const key=`${n}/${ready}/${event}`;
  if(panel.firstElementChild.dataset.quad===key)return;
  panel.firstElementChild.dataset.quad=key;
  alarm.textContent=basic?`Pass ${Math.min(2,Math.floor(n/program.length)+1)} of 2`:
    hits.length&&hits[0]<=t?`First report · ${hits[0]}`:t===s.end?"No report this cycle":"Watching…";
  const result=ready?" = "+g.bit:"";
  const readout=panel.querySelector(".duet-rule");
  readout.innerHTML=`<strong>${opNames[g.op]} · ${expr[g.op]}${result}</strong><span>P ${g.flag} · D ${g.datum}</span>`;
  panel.querySelector(".quad-time").textContent=n===cycles?"Controller returns":`Instruction ${n} · tick ${g.t}`;
  if(stages.length){
    panel.querySelectorAll(".quad-steps>div").forEach((el,i)=>{
      const step=stages[i],active=step.times[0]<=t&&(!stages[i+1]||t<stages[i+1].times[0]);
      el.classList.toggle("here",active);
      el.classList.toggle("used",t>=step.times[0]);
      el.querySelectorAll(".quad-read").forEach((b,j)=>{
        const value=s.flip&&s.mode==="cascade"&&!i&&!j?"1→0":step.values[j];
        b.querySelector("b").textContent=t>=step.times[j]?value:"·";
      });
    });
  }else{
    panel.querySelectorAll(".quad-list button").forEach((b,j)=>{
      const current=basic?Math.min(Math.floor(n/program.length),1)*program.length+j:j;
      const item=basic?all[current]:s.events[current],seen=t>=(basic?item.t+8:item.tick);
      if(basic){b.dataset.pass=item.t+8;b.title="Jump to tick "+(item.t+8);}
      b.classList.toggle("read",seen);
      b.setAttribute("aria-pressed",String(current===(basic?n:event)));
      b.querySelector("b").textContent=seen?(basic?item.bit:item.value):"·";
    });
  }
}
