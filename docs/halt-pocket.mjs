// Pocket uses two appointments. Both bits enter through one raw queue launch.
// The source interpreter only annotates cells after the physical simulation.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {preload} from "./zero-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps} from "./halt.mjs";
import {phase,west} from "./halt-lab.mjs";

const table=["1","01",""],loc=[-7,-22,-27,-35];
const hop=x=>x^((x>>1n)|(x>>2n));

function build(w){
  const limit=2+Number(w[0]),ray=loc[limit];
  const tick=8*(2**(3*limit)-age(w[0]+"0"));
  const index=10+8*tick-11*Math.floor((2*tick+2)/3);
  const pin=29+13*index;
  let x=0xa600000000n>>BigInt(35+ray);
  for(let t=0;t<8*(3238+age(w));t++)x=hop(x);
  const top=little(x,5-ray),drive=new Uint8Array(tick);
  for(let t=0;t<tick;t++){
    drive[t]=Number(x&3n);
    x=hop(x);
  }
  const pad=Array.from({length:pin-17-9-tick},(_,i)=>phase(37+9+tick+i-(pin-17))).join("");
  const patch=preload(tick,pad+little(9937,17),drive);
  return {seed:row(patch+top,9,west),tick,pin,limit,ray,end:tick+54+26*index+22};
}

// Scan the same stationary strip on every physical tick. No access to
// source steps, the appointed time, the chosen input or the selected pin.
function observe(sim){
  let triple=null,pair=null,broken=null,echo=null;
  const column=new Uint8Array(sim.end+1),quartet=[];
  const joined=new Uint8Array(sim.end+1),breaks=[];
  const cycle="01101011100".repeat(2);
  const quiet=new Set(Array.from({length:11},(_,i)=>parseInt(cycle.slice(i,i+5),2)));
  let window=0;
  for(let t=0;t<=sim.end;t++){
    const b=sim.cell(t,2);
    column[t]=b;
    joined[t]=b&sim.cell(t,0);
    window=(2*window+joined[t])&31;
    if(t>=4&&!quiet.has(window))breaks.push(t);
    if(pair===null&&t&&!b&&!column[t-1])pair=t;
    if(!broken&&t>=11&&column[t-11]!==b)broken={tick:t,old:column[t-11],bit:b};
    if(triple===null&&!b&&!sim.cell(t,1)&&!sim.cell(t,3))triple=t;
    if(echo===null&&sim.read(t,-2,4)==="0011")echo=t;
    const a=sim.cell(t,-11),u=sim.cell(t,-8),c=sim.cell(t,-7),d=sim.cell(t,-1);
    if(!(a||u)||!(a||c)||!(u||d)||a&&u&&d)quartet.push(t);
  }
  check(pair===(broken?.tick??null));
  check(pair===null?triple===null&&echo===null:
    triple===pair-1&&echo===pair+1&&broken.old===1&&broken.bit===0);
  check(pair===null?!quartet.length:quartet[0]===pair+5);
  check((breaks[0]??null)===pair);
  return {triple,pair,broken,echo,column,quartet,chorus:{joined,breaks}};
}

function visits(w,layout){
  const {tick,pin,limit,ray}=layout,visits=[];
  let tape=w;
  for(let j=0;j<=limit;j++){
    const t=8*(8**j*age(tape)-age(w));
    if(t>tick)break;
    const slot=j%3,write=tape[0]==="1"?table[slot]:"";
    const site=pin-tick+loc[j]-ray+t;
    visits.push({tick:t,site,slot,tape,write});
    if(!tape)break;
    tape=tape.slice(1)+write;
  }
  return visits;
}

export function pocket(p){
  const w=p.word;
  if(!/^[01]{2}$/.test(w))throw Error("Enter exactly two bits. Try 00, 01, 10 or 11.");
  const setup=build(w),{seed,tick,pin,end}=setup,edit=[tick,pin];
  const sim=packedOrbit(seed,end,-540,pin+540,changes(p,edit));
  const {triple,pair,broken,echo,column,quartet,chorus}=observe(sim);
  const log=visits(w,setup),empty=!log.at(-1).tape;
  check(empty===(w[1]==="0")&&sim.cell(tick,pin)===Number(empty));
  check(pair===(empty!==!!p.flip?end-22:null));
  check(sim.read(tick,pin-17,17)===little(9937,17));
  const at=(t,x,n,id,label,info,role)=>point(sim,t,x,n,taps(n),id,label,info,role);
  const events=[];
  for(const [j,v] of log.entries()){
    const {tick:t,site:x,tape,slot,write}=v;
    check(sim.cell(t,x)===Number(!tape));
    if(!tape)break;
    const action=write?"Append "+write+".":"Append nothing.";
    const next=tape.slice(1)+write;
    events.push(at(t,x,1,"#"+j,(j===2?"Read the new 1":"Queue "+tape)+" · slot "+slot,
      "This moving cell is 0 because the queue has data. Consume "+tape[0]+". "+action+
      " The next queue is "+(next||"empty")+". "+(j===2?"The first instruction wrote this 1.":
      "Site 2 keeps its own eleven-tick rhythm."),"Empty test"));
  }
  events.push(at(tick,pin,1,"Key",empty?"Empty queue · release":"No empty launch",
    (empty?"The final empty test is the key input. A high sends a wave back to the observer.":
      "The key sees a low. The queue continues. This appointment falls between real launches.")+
    (p.flip?" On this diagnostic run we flip this cell immediately after reading it.":" Flip this one cell to reverse the result."),
    "Release cell"));
  const reading=end-22;
  events.push(at(reading-11,2,1,"High","One cycle earlier",
    "Site 2 is high. Compare this bit with the same site eleven ordinary Rule 30 steps later.","Site 2"));
  if(pair!==null){
    events.push(at(triple,1,3,"Low","Three adjacent zeros",
      "This is the first 000 at sites 1, 2 and 3. These cells force the center to stay low for one more tick.","Sites 1–3"));
    events.push(at(pair,2,1,"00","The first missed high",
      "The two latest readings are 00. Site 2 was high eleven ticks ago. The receiver only has to remember the previous bit to detect this break.","Site 2"));
    events.push(at(echo,-2,4,"Echo","The second alarm",
      "One tick later sites −2 through 1 first show 0011. All three tests scanned every tick from the initial row.","Sites −2 to 1"));
    const report=(t,id,title,info)=>point(sim,t,-11,11,[0,3,4,10],id,title,info,"Four sites");
    events.push(report(quartet[0],"Four","An alarm you can join late",
      "Read A, B, C, D at sites −11, −8, −7 and −1. Report for AB, AC or BD equal to 00, or for ABD equal to 111. All four bits are high now."));
    events.push(report(quartet[1],"Again","The alarm repeats",
      "This time B and D are both low. Start listening at any later tick and these four sites will eventually report again. No record of the first break is needed."));
    events.push(report(quartet.at(-1),"More","Another report",
      "These four samples come from one row. The proof guarantees infinitely many reports without assuming regular gaps between them."));
  }else{
    events.push(at(reading,2,1,"High","The high returns",
      "The previous bit was 0. The current bit is 1, exactly as it was one period ago. No 00 has appeared.","Site 2"));
    events.push(at(end,2,1,"Loop","The rhythm continues forever",p.flip?
      "The source exhausted its queue. Only the separate cell edit kept the oscillator running.":
      "The tag program reaches the same three-command writing cycle again and again. Lean proves every future sample at site 2.","Site 2"));
  }
  const result=lesson(sim,p,events,edit,"Moving queue · stationary clock",
    "The moving empty test and the fixed column use different sites. Only site 2 is needed to recognize two zeros.",
    {first:echo,triple,quartet,chorus,compareAt:reading,column:{first:pair,broken,bits:column},pocket:{log,pin,tick,empty,key:sim.cell(tick,pin)}});
  const regions=result.regions;
  result.regions=t=>[[2,1,pair!==null&&(t===pair||t===pair-1)?"data":"pulse"],...regions(t)];
  result.siteAxis=true;
  return result;
}
