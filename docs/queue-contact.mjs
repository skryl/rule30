// A genuine stationary detector on a restricted queue family. The
// initial cone includes the launch and the prepared returning reader.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {detector} from "./commands.mjs";
import {check} from "./readback.mjs";
import data from "./observe-data.mjs";

const reverse=s=>[...s].reverse().join("");

export function qcontact(p){
  if(!/^[01]$/.test(p.word))throw Error("Enter either 0 or 1.");
  const b=+p.word,{start,origin,due,capture,word,west}=data.contact[b];
  const seed=row(reverse(BigInt(west).toString(2).padStart(origin-start,"0"))+
    reverse(BigInt(word).toString(2)),start);
  const edit=[capture,origin+capture],end=due+60;
  const sim=packedOrbit(seed,end,-520,origin+capture+520,p.flip?new Map([edit]):null);
  const events=[],at=(t,id,title,info)=>{
    events.push(point(sim,t,origin+t,1,[0],id,title,info,"Tap 5"));
  };
  at(0,"In","A one-bit queue",
    "The rule consumes one bit. On a one it writes a new one at the back. The highlighted tap travels right by one site per tick.");
  at(1600,"End",b?"Find the old end":"After the queue emptied",
    b?"The append search finds the old end of the tape. Tap 5 reads one. This is an internal search, so it does not mean the program halted.":
    "The zero has already been consumed. No new data were written. Compare this same tap with the run on input 1.");
  at(3648,"Read",b?"Read a generated one":"A difference at the same tap",
    b?"The next pop reads the newly written one. At the end of that pop, tap 5 is zero.":
    "On input 1 the next pop just read a new one. Here the tape is empty and the same tap is high.");
  at(5696,"Pass","One more visit",
    "The controller approaches the tap from the left. Its contact time is the same on both inputs.");
  at(capture,"Pick","Capture at site "+edit[1].toLocaleString("en-US"),
    p.flip?"Diagnostic run. Flip just this one cell after reading it. All later updates use Rule 30.":
    "The rows agree everywhere to the left of this site. A single bit enters the returning controller. Try flipping it in a diagnostic copy.");
  const {first,locked}=detector(sim,end);
  check(events.slice(1).map(e=>e.value).join("")===(b?"1010":"0101"));
  check(sim.cell(due,2)===(1-b^Number(p.flip))&&
    (first===due+1||locked===end)&&(first===due+1)===(sim.cell(due,2)===1));
  events.push(point(sim,due,2,1,[0],"Test","The answer reaches site 2",
    "The detector has checked sites 0 and 1 at every tick. A one at site 2 now makes the next pair 01.","Cell 2"));
  events.push(point(sim,first??locked,0,2,[0,1],"Stop",first?"The first 01":"Permanent silence",
    first?"This is the first 01 at the fixed detector. The simulator checked every preceding tick.":
    "Sites 1 through 13 now belong to a set proved to prevent any future 01 at the detector.","Sites 0–1"));
  const stages=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,
    tag:e.id,reads:[[e.tick,e.label]],result:e.value}));
  return finish(sim,p,events,{span:114,edit,comparison:due,qcontact:{first,locked,capture},
    schedule:["From the queue to a fixed site",stages,
      "The read time is chosen before the run. This alarm covers one rule with one variable bit."]});
}
