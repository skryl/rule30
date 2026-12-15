// Fixed table 1, empty, empty, empty. Mark phase 1. The compact
// installation uses z=0 and one original tape bit at most.
import {pilotOrbit} from "./pilot-strip.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

export function bell(p){
  if(!/^[-01]$/.test(p.word))throw Error("Enter 1, 0 or − for an empty tape.");
  const empty=p.word==="-",one=p.word==="1";
  const rank=empty?13:64*13-(one?25:3);
  // Empty suffix at address 1. An appended one in this odd marked
  // slot has charge 26−23. The observer waits for this gain after pop.
  const gain=64*((64*13-(26-23))-13);
  const sim=pilotOrbit(rank,one?32*(64+gain)+1:110);
  const events=[],stages=[];
  function gate(t,kind,title,info){
    const triple=sim.read(t,t+9,3),out=sim.cell(t+1,t+10);
    const valid=kind!=="Early";
    check(out===(+triple[0]^(+triple[1]|+triple[2])));
    if(valid){
      const head=sim.cell(t,t+15),armed=sim.cell(t,t+29);
      check(triple==="1"+(1-head)+(1-armed)&&out===(head&armed));
    }else check(triple==="100"&&out===1);
    events.push(point(sim,t,t+9,3,[0,1,2],kind,title,info,"Inputs"));
    const label=!valid?"A false alarm":out?"A real marked one":"No mark";
    const note=!valid?"The next cell is high. There is no instruction here. Watching this cell continuously would give the wrong answer.":
      out?"The one written by phase 0 has reached phase 1. This is a genuine mark. The reader supplied the instruction time.":
      "This is the output of one ordinary Rule 30 update. The head and phase conditions do not both hold.";
    events.push(point(sim,t+1,t+10,1,[0],"Out",label,note,"Gate"));
    stages.push({t,after:t+1,tag:kind,result:!valid?"Ignore":out?"Mark":"Low",
      reads:[[t,"Inputs "+triple],[t+1,"Output "+out]]});
  }
  gate(0,"Start",empty?"An empty tape":"Read "+p.word+" in phase 0",
    empty?"There is no instruction to execute. The source never marks, but Rule 30 keeps running.":
    one?"A one selects the first rule. The rule appends a new one. The phase is still zero.":
    "A zero is consumed without appending anything. The next tape is empty.");
  if(empty||one)gate(empty?96:64,"Early","The same three inputs",
    "The cells read 100 between instructions. The 1 on the left turns this update into NOR of the two zeros.");
  let pop=null,launch=null;
  if(!empty){
    const target="0".repeat(26)+"1";
    for(let t=32;t<=32*64;t+=32){
      if(sim.read(t,t-28,27)===target){pop=t;break;}
    }
    check(pop!==null&&sim.cell(pop,pop-29)===1);
    launch=pop+(one?32*gain:0);
    if(one){
      events.push(point(sim,pop,pop-29,28,[0,27],"Pop","The old one is gone",
        "This is the first clearance. The tape suffix is empty. The reader now waits for the return with the new one in place.","Edges"));
      stages.push({t:pop,after:launch,tag:"Append",result:"Tape 1",
        reads:[[pop,"Clear band"],[launch,"Head "+sim.cell(launch,launch+15)]]});
    }
    gate(launch,"Next",one?"Read the newly written one":"The tape is now empty",
      one?"Both conditions hold. A one is at the head and phase 1 is marked. The three inputs are identical to the earlier false alarm.":
      "Empty is high on line 2. The second command has no data to read.");
  }
  return finish(sim,p,events,{span:88,center:t=>t+5,bell:{pop,launch},
    schedule:["One gate at different times",stages,
      "Each output follows its three inputs by one tick. An observer identifies the instruction starts. No cell is edited."]});
}
