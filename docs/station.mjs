import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {stationWall,stationMark,radialWall,radialMiddle} from "./controller-data.mjs";

const seed=(left,x)=>row(left+[...x.toString(2)].reverse().join(""),1-left.length);
const change=(p,edit,canFlip)=>{
  if(p.flip&&!canFlip)throw Error("This input has no certified diagnostic. Choose the suggested inputs to flip a cell.");
  return p.flip?new Map([edit]):undefined;
};

export function station(p){
  const far=p.mode==="remote";
  if(far?!/^(238|510)$/.test(p.word):!/^(35|1088)$/.test(p.word))
    throw Error(far?"Choose record site 238 or 510.":"Choose the early write at 35 or the later read at 1088.");
  const a=p.state>>1,b=p.state&1,canFlip=!far||!p.state;
  const x=far?0x1c7c1310000831adn|(BigInt(a)<<17n)|(BigInt(b)<<49n):BigInt(4521|(132<<13));
  const rounds=far?13:5,edit=far?[544,+p.word]:p.word==="35"?[35,1]:[1088,26];
  const sim=packedOrbit(seed(stationWall,x),272*rounds-1,-550,1100,change(p,edit,canFlip));
  const events=[],alarms=[],reads=[];
  const put=(...args)=>events.push(point(sim,...args));
  if(far)put(0,18,33,[0,32],"PQ","Start two records",
    "Only sites 18 and 50 carry the input bits. One fixed controller on the left will bring both results back to site 1.","P · Q");
  else put(0,1,26,[25],"In","A blank destination",
    "The last occupied site is 21. Follow the signal to site 26 and back to the reader at site 1.","Site 26");
  for(let t=0;t<=sim.end;t++){
    const alarm=sim.cell(t,1)===1&&sim.read(t,-25,26)===stationMark;
    if(alarm){check(t%272===35);alarms.push(t);}
    if(t%272!==35)continue;
    const bit=sim.cell(t,1),flipped=p.flip&&edit[0]===t;
    check(sim.read(t,-25,26)===stationMark&&alarm===!!bit);
    reads.push(bit);
    for(let j=0;j<=20;j++)check(sim.cell(t+29+j*10,-20+j)===(1^bit^Number(flipped)));
  }
  const comparison=far?3299:1123,output=reads.at(-1);
  if(far){
    check(reads[0]===a&&reads[1]===b&&sim.cell(544,510)===a&&sim.cell(544,238)===b);
    check(reads.slice(2,-1).every(v=>!v)&&output===(1^a^b^Number(p.flip)));
    put(35,-25,27,[26],"P","First read","The marker on the left identifies the sample. Site 1 contains P.","P");
    put(307,-25,27,[26],"Q","Second read","After one complete return, site 1 contains Q.","Q");
    put(544,238,273,[272,0],"Save","The records are far apart",
      `Site 510 holds P and site 238 holds Q. ${p.flip?"The comparison inverts only site "+p.word+" now.":"Both positions were blank at tick zero."}`,"P · Q");
    for(let i=2;i<12;i++){
      const t=272*i+35;
      put(t,-25,27,[26],i-1,`Quiet read ${i-1} of 10`,
        "The marker reaches the station again. Its incoming value is zero. The stored differences survive this quiet interval.","Site 1");
    }
    put(comparison,-25,27,[26],"XNOR","Return to the same reader",
      "The two records now control site 1. Matching bits yield one. Different bits yield zero. The read itself uses the same physical marker as before.","XNOR");
  }else{
    check(!reads[0]&&output===1-Number(p.flip));
    put(35,-25,27,[26],"A","The first answer",
      "The ordinary answer is zero. Choose 35 to change just this answer in a separate copy.","Site 1");
    for(let i=1;i<4;i++)put(35+272*i,-25,27,[26],i,"Another visit",
      "The same 26 cells mark the next sample. Each visit sends the complement back toward the reader.","Site 1");
    const fresh=sim.cell(1088,26);
    check(fresh===1-Number(p.flip&&p.word==="35")&&sim.cell(1088,3)===0);
    put(1088,3,24,[0,23],"New","Read beyond the initial word",
      "The old bit is one. Its complement at site 3 and the fresh data at site 26 are ready. Choose 1088 to change site 26 before the AND.","NOT old · data");
    put(comparison,-25,27,[26],"AND","Old AND data",
      "A one completes the 27-cell alarm. Changing the early answer or just the fresh operand can reverse this result.","AND");
  }
  for(const j of [0,10,20])put(comparison+29+10*j,-20+j,1,[0],"¬","Follow the complement",
    `The outgoing signal is ${1-output}. It travels one site right every ten ticks. There are 21 verified readings on the way back.`,"Return");
  return finish(sim,p,events,{span:102,alarms,reads,edit,canFlip,comparison});
}


export function radial(p){
  if(!/^(?:[4-9]|10)$/.test(p.word))throw Error("Choose four through ten visits.");
  const [u,v,a,b]=[...p.state.toString(2).padStart(4,"0")].map(Number);
  const x=BigInt(radialMiddle|u|(v<<1))|(BigInt(a)<<31n)|(BigInt(b)<<38n);
  const canFlip=!!(u&&v||!u&&!v&&a!==b),edit=[1,1];
  const sim=packedOrbit(seed(radialWall,x),173*(+p.word),-550,1250,change(p,edit,canFlip));
  const events=[],reads=[],address=(1-(u|v))^Number(p.flip);
  for(let i=0;i<+p.word;i++){
    const j=i+1,t=173*i,old=sim.cell(t,j),other=sim.cell(t,j+1),answer=sim.cell(t+1,j);
    const kept=answer^Number(p.flip&&i===0);
    check(sim.cell(t,i)===1&&answer===1-(old|other)&&sim.cell(t+173,j+1)===kept);
    check(!i||old===reads.at(-1).kept);
    if(i<=3)check(sim.cell(t,32+t)===a&&sim.cell(t,39+t)===b);
    if(i===1)check(old===address&&other===1-address);
    if(i===2)check(!old&&other===(address?a:b));
    reads.push({t,old,other,kept});
    const label=["Choose an address","Clear the register","Read "+(address?"A":"B")][i]??"Use the last NOR";
    const info=["The first two bits form NOR. A one selects A at site 32 and a zero selects B at site 39.",
      "The address meets its complement. Their NOR is zero. The original data remain on two separate paths.",
      `The zero meets the selected bit ${other}. Both original bits are still at sites 378 and 385.`][i]??
      "The previous answer arrives at a new gate. Its other input comes directly from the evolving row.";
    events.push(point(sim,t,j,i?2:39,i?[0,1]:[0,1,31,38],"N"+(i+1),label,info,i?"State · input":"P Q · A B"));
    events.push(point(sim,t+1,j,1,[0],"Out","NOR result",
      `NOR(${old}, ${other}) = ${answer}. ${p.flip&&!i?"The edited copy changes only this result. ":""}The next gate will receive ${kept} at tick ${t+173}.`,"NOR"));
    for(let k=0;k<15;k++)check(sim.cell(t+17+10*k,i-13+k)===kept);
  }
  events.push(point(sim,sim.end,+p.word+1,1,[0],"In","Ready to use again",
    "The same rule continues at successive locations. Selection from the pair A and B has been proved for one read.","Next input"));
  return finish(sim,p,events,{span:98,edit,canFlip,reads,comparison:173});
}
