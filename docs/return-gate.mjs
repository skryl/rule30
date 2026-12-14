// The two cards run in the same Rule 30 light cone. The table only sets
// how long to watch. Every displayed bit is read directly from the orbit.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const left=0x41e20f2c7d80e18b44aed73259ba55n.toString(2).padStart(122,"0");
const limits=[17,67,95,254,406,883,1828,3943,7434];
const site=k=>1-2*k;
export function threegate(p){
  if(!/^[01]{3}(\/(64|128|256|512|1024|2048|4096|8192|16384))?$/.test(p.word))
    throw Error("Enter three bits and an optional distance. Try 101/256. Distances are powers of two from 64 through 16384.");
  const [bits,d="64"]=p.word.split("/"),distance=+d,[r,s,t]=bits;
  const seed=row(left+r+"11111"+s+"0"+t+"0".repeat(distance-9)+p.state,-121,"1111000001000");
  const visits=limits[Math.log2(distance)-6],end=14*visits;
  // For 101 the last T is the only differing operand between the two
  // runs. At other settings demonstrate the independently loaded T.
  const flipAt=bits==="101"?visits-1:0,edit=[14*flipAt,site(flipAt)+8];
  const sim=packedOrbit(seed,end,site(visits)-128,128,p.flip?new Map([edit]):undefined);
  const events=[],stages=[];
  const marks=[0,1,2,3,...Array.from({length:6},(_,j)=>visits-6+j)];
  for(const k of marks){
    const tick=14*k,x=site(k),swap=p.flip&&flipAt===k;
    const u=sim.cell(tick,x),v=sim.cell(tick,x+6),w=sim.cell(tick,x+8);
    const z=sim.cell(tick+14,x-2);
    check(z===Number(!(u&&!v&&(w^Number(swap)))));
    const intro=!k?"The remote input is "+p.state+" at site "+(distance+1)+". ":
      k===visits-1&&bits==="101"?"The two remote settings agree on R and S here. T carries the difference. ":"";
    const note=swap?"After this sample the diagnostic changes T to "+(1-w)+".":
      "The answer becomes R two sites to the left after 14 ticks.";
    events.push(point(sim,tick,x,9,[0,6,8],"G"+(k+1),"Gate "+(k+1)+" reads "+u+v+w,intro+note,"R S T"));
    const before=""+u+v+w+(swap?" → "+u+v+(1-w):"");
    stages.push({t:tick,after:tick+14,tag:"Gate "+(k+1),reads:[[tick,before]],result:z});
  }
  const result=sim.cell(end,site(visits));
  events.push(point(sim,end,site(visits),1,[0],"R","The new R is "+result,
    bits==="101"&&!p.flip?"Change the remote input to compare the first different answer. All earlier R values match.":
    "The run can continue. This checkpoint is the end of the displayed interval.","New R"));
  return finish(sim,p,events,{span:82,center:t=>5-Math.floor(t/7),edit,comparison:edit[0]+14,
    threegate:{distance,visits,result},schedule:["One gate every 14 ticks",stages,
      "The tiles show the first four and last six gates. Every intervening tick runs in the same orbit. Only 101 gives zero."]});
}
