// Compact generator for the registers in Rule30/CollisionBank.lean.
// All inputs are written before the first tick. The two exteriors repeat B.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {A,B} from "./packet-engine.mjs";

const expand = s => Array.from(s, c => c==="A" ? A : B).join("");
const reverse = s => [...s].reverse().join("");
const start = "0000100001001001";
const marker = "0000100011100001";
const states = ["0110110010111001",marker];
const flags = [B.repeat(4),start+B.repeat(4).slice(16)];
const sources = ["BBAABBABABABAAABB","BBAABABBAABAAABBB"].map(expand);
const words = ["BABAAABBB","BBAAAABBB"].map(expand);
const lag = expand("BBAABBBABABAAAABB");
const emit = expand("BBBBABABABBAAABB");
const table = ([lo,hi]) => expand((hi==="1"?"BBAABABB":"BBAABBAB") +
                                  (lo==="1"?"ABABABAAABB":"AABABBAAABB"));

export const bankExamples = [
  {flags:"1", source:"0", tables:["10"], data:"01"},
  {flags:"1", source:"1", tables:["10"], data:"01"},
  {flags:"01", source:"01", tables:["10"], data:"010010"},
];

// A table string stores the low choice first. Weights default to zero.
export function bankSeed({flags:enable,source,tables=[],weights=[],data}) {
  if(![enable,source,data].every(s=>typeof s==="string" && /^[01]+$/.test(s)) ||
      enable.length!==source.length || !Array.isArray(tables) ||
      !tables.every(t=>typeof t==="string" && /^[01]{2}$/.test(t)) ||
      !Array.isArray(weights) || weights.length>tables.length ||
      !weights.every(n=>Number.isSafeInteger(n) && n>=0))
    throw Error("Use binary flags, sources and data with two bits per table.");
  const n=source.length, cost=weights.reduce((a,b)=>a+b,0);
  const base=732+216*tables.length+900*cost, limit=1+2*cost;
  const guards=Math.floor((2*base+240*n+60*limit)/60)+2;
  const front=12+60*guards-base, left=front-156*(guards+data.length);
  const maxIndex=4*(n-1)+limit, horizon=base+96*guards+156*maxIndex;
  if(data.length<=maxIndex)throw Error(`Use at least ${maxIndex+1} final data bits.`);
  const requests=[...source].map((d,i)=>sources[d]+flags[enable[i]]).join("");
  const plan=emit+lag.repeat(2)+tables.map((t,i)=>
    lag.repeat(5*(weights[i]??0))+table(t)).reverse().join("");
  const patch=[...data].reverse().map(d=>words[d]).join("")+
    words[0].repeat(guards)+plan+requests;
  return {seed:row(patch,left,reverse(B),B),base,guards,horizon,front,
    requestStart:front+plan.length, end:horizon+83};
}

// This continuous detector has no access to the input strings.
export function pollBank(sim,horizon) {
  for(let tick=0;tick<=horizon;tick++){
    if(sim.cell(tick,12) || sim.read(tick,12,16)!==marker)continue;
    const bit=sim.cell(tick,-110), inverse=sim.cell(tick,-102);
    const triple=sim.read(tick+82,-21,3), after=sim.cell(tick+83,-20);
    if(bit===inverse || triple!=="1"+bit+"0" || after!==inverse)
      throw Error("Selected word did not reach both taps.");
    return {tick,bit,inverse,triple,after};
  }
  return null;
}

export function bankReplay(options) {
  const {seed,base,guards,horizon,front,requestStart,end}=bankSeed(options);
  const sim=packedOrbit(seed,end,Math.min(seed.start-32,-200),seed.start+seed.data.length+48);
  const report=pollBank(sim,horizon);
  const events=[];
  if(!report)return {sim,report,events,front,requestStart};
  report.address=(report.tick-base-96*guards)/156;
  // Replay the actual trits after measuring the stationary output.
  // These reads never modify the orbit or decide when the detector fires.
  let k=0;
  while(k<options.flags.length && sim.read(0,requestStart+372*k+292,16)!==start)k++;
  if(k===options.flags.length)throw Error("No active launch.");
  function trit(tick,site,label){
    const raw=sim.read(tick,site,16), bit=states.indexOf(raw);
    if(bit<0)throw Error("Malformed table register.");
    events.push({tick,site,raw,label,bit});
    return bit;
  }
  let t=192+240*k, x=requestStart+t;
  let d=trit(t,x,"First selected bit");
  for(let i=0;i<(options.tables?.length??0);i++){
    t+=216;x-=110;
    d=trit(t,x,`Table ${i+1} entry ${d}`);
    const pauses=5*(options.weights?.[i]??0), delay=pauses*(180+24*d);
    t+=delay;x+=delay-292*pauses;
  }
  for(let i=0;i<2;i++){
    const delay=180+24*d;
    t+=delay;x+=delay-292;
    d=trit(t,x,`Delay ${i+1}`);
  }
  const delay=180+12*d;
  t+=delay;x+=delay-284;
  trit(t,x,"Memory entry");
  if(t+96*(guards+report.address)!==report.tick || x-60*(guards+report.address)!==12)
    throw Error("Arrival time and location disagree with the measured register.");
  return {sim,report,events,front,requestStart};
}
