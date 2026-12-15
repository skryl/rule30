// A fixed station on the growing word, and a moving tap on the
// compact Queue panel. Neither observer changes any cell.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {rayOrbit} from "./ray.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const little=x=>[...x.toString(2)].reverse().join("");

export function stopcell(p){
  if(!/^[01]$/.test(p.word))throw Error("Enter 0 or 1 for site 183.");
  const data=0x47899649282e86f000000001c5b8n^(BigInt(p.word)<<134n);
  const west=0x616731d99ced277392fc8e7f03e9c0c217n.toString(2).padStart(137,"0");
  const seed=row(little(0x2a9c7f2an)+little(data),19,west);
  const sim=packedOrbit(seed,485,-520,740);
  // Sample every tick. Only the latest twelve readings matter.
  let first=null,history="";
  for(let t=0;t<=sim.end;t++){
    history=(history+sim.cell(t,0)).slice(-12);
    if(first===null&&/^10.{9}0$/.test(history))first=t;
  }
  const decision=sim.cell(264,69);
  check(first===(decision?485:null));
  const events=[
    point(sim,0,183,1,[0],"In","Change one input bit",
      "The register begins at site 49. Change site 183 before starting. Both runs have the same controller and the same repeating background."),
    point(sim,253,72,7,[0,1,2,3,4,5,6],"Word","After 23 passes",
      "Each pass takes eleven ticks. The low end of the word is now at site 72. Read the seven cells from left to right, least significant bit first.","Data"),
    point(sim,264,69,1,[0],"Turn",decision?"Send a signal back":"Keep moving right",
      decision?"The word directs a turn. A disturbance will travel left toward the station at site 0. The station has no access to this decision.":
        "From this pass onward the word stays in a class that can never cause a turn. The station will see the undisturbed background forever."),
    point(sim,474,0,1,[0],"One","Start with 1",
      "The station has been reading site 0 at every tick since the start. This one begins the final twelve readings shown here."),
    point(sim,475,0,1,[0],"Zero","A possible signal",
      "Both runs show 10. Skip nine readings for this candidate. The station keeps checking every other possible start in parallel."),
    point(sim,485,0,1,[0],"Test",first===null?"No signal, ever":"The first signal",
      "Site 0 reads "+history+". "+(first===null?"The last bit is high. The proof of silence comes from the word invariant, beyond this finite replay.":
        "A low final bit completes the match. It would have been high on the intact background."),"Site 0")
  ];
  const stages=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,
    tag:e.id,reads:[[e.tick,e.label]],result:e.value}));
  return finish(sim,p,events,{span:112,stopcell:{first,history,decision},
    schedule:["Read one site continuously",stages,
      "Only the three readings at offsets 0, 1 and 11 matter. The other nine bits can be anything."]});
}

// The choices select different times on the same orbit of 11.
// The program header and a general address are absent here.
export function siren(p){
  if(!["0110","0000","1000","-"].includes(p.word))
    throw Error("Enter 0110, 0000, 1000 or − for the empty word.");
  const bits=p.word==="-"?"":p.word;
  let body=0;
  for(const b of [...bits].reverse())body=8*body+4+2*Number(b);
  const launch=32*(1+body)+1;
  const sim=rayOrbit(row("11"),launch+16*32);
  const clear=t=>sim.read(t,t-24,23)==="0".repeat(22)+"1";
  let heard=launch+32;
  while(heard<=sim.end&&!clear(heard))heard+=32;
  check(heard<=sim.end);
  const bit=sim.cell(heard,heard-25);
  check((bit===0)===(bits==="0110"));
  const events=[
    point(sim,0,0,2,[0,1],"In","Start with two ones",
      "Every choice starts from these two ones. Choose a word to inspect its storage time on this same orbit. This small example omits the program header.","Seed"),
    point(sim,33,8,24,[0],"Low","An early low",
      "Watch the cell 25 sites behind the moving origin. Here it is low even on an empty tape. The band to its right has extra ones, so the reader ignores it.","Tap 4")
  ];
  if(bits)events.push(point(sim,launch,launch-25,24,[0],"Data","Inspect "+bits,
    "The chosen word is stored now. Begin checking the band every 32 ticks, starting one interval after this row. The tap alone cannot identify the word.","Tap 4"));
  events.push(
    point(sim,heard-32,heard-25-32,24,[0],"Wait","The band is still busy",
      "There must be exactly 22 zeros then one high bit to the right of the tap. At least one extra cell is high. Wait one more interval.","Tap 4"),
    point(sim,heard,heard-25,24,[0],"Read",bit?"Ordinary output":"Flag detected",
      "The first clear band arrives after "+(heard-launch)/32+" intervals. "+(bit?"The tap is high. The output has no flag.":
      "The low tap identifies the reserved word. The observer still had to know when to start searching."),"Tap 4")
  );
  const stages=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,
    tag:e.id,reads:[[e.tick,e.label]],result:e.value}));
  return finish(sim,p,events,{span:96,center:t=>t-12,siren:{launch,heard,bit},
    schedule:["Listen after a write",stages,
      "The highlighted tap moves one site right per tick. All four choices use the same two-cell seed."]});
}
