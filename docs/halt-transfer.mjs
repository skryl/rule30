// Two physical Queue readers on the same orbit. The second input is
// recovered from the simulated comparison band, never assigned here.
import {spruceRow} from "./halt-transfer-input.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {changes,lesson,taps} from "./halt.mjs";

const contacts=[[6,72],[790,849],[6157,-1149]];
const bands=["011010110111","011100011111"];
const target="0111110101110100011";

export function spruce(p){
  if(!/^[01](?:\/[012])?$/.test(p.word))throw Error("Enter 0 or 1. Optionally add /0, /1 or /2 for the edit.");
  const [input,choice="1"]=p.word.split("/"),b=Number(input),pick=Number(choice);
  if(!b&&p.flip)throw Error("Use input 1 to change a live contact.");
  const edit=b?contacts[pick]:undefined,end=9850;
  const sim=packedOrbit(spruceRow(b),end,-1630,1390,changes(p,edit));
  const second=bands.indexOf(sim.read(6157,-1157,12));
  check(second===(p.flip&&pick<2?0:b));
  check(sim.cell(4323,1)===second&&sim.cell(6157,-1149)===second);
  const hits=[];
  for(let t=0;t<=end;t++){
    if(sim.cell(t,-1066)===0&&sim.read(t,-1066,19)===target)hits.push(t);
  }
  check(b&&!p.flip?hits.length===1&&hits[0]===6255:hits.length===0);
  const events=[];
  const at=(tick,site,n,id,label,info,role,indices=taps(n))=>{
    const note=edit?.[0]===tick?(p.flip?" Flip this cell just after sampling.":" The flip button targets this contact."):"";
    events.push(point(sim,tick,site,n,indices,id,label,info+note,role));
  };
  at(0,66,1,"In","Only site 66 depends on the input",
    "The first Queue starts with 0"+b+". It removes zero. Its next command reads the bit highlighted here. The second Queue has no separately entered tape.","Input bit");
  at(6,72,1,"A","First writer reads "+b,
    b?"This phase appends a one. The generated symbol has to reach the marked phase before the result can travel west.":
      "No symbol is appended. A zero result will still reach the second Queue.","Writer A");
  if(!b||p.flip&&pick===0){
    at(54,113,1,"Stop","First tape exhausted",
      "The first Queue has no generated head. The intervening cells keep evolving. The next checkpoint reads the result.","Moving band");
  }else{
    at(790,849,1,"A′","A generated one is encoded low",
      "The first Queue has reached its marked command. At this particular contact a physical zero represents a logical one.","Generated A");
  }
  at(4323,1,1,"Hold","The result returns to site 1",
    "The first Queue has supplied "+second+". This is the ordinary value on the row. The following 1,834 ticks turn that bit into a second Queue input.","Register");
  at(6157,-1157,12,"B","Second writer reads "+second,
    "The complete twelve-cell band encodes the singleton tape "+second+". The same second program runs for either value. Highlighted site −1149 is its writer.","Writer B",[8]);
  at(6158,-1144,1,"Rule","The second table says append one",
    "The same rule bit appears on both branches. The preceding writer selects whether to use it.","Program B");
  if(!second){
    check(sim.read(6163,-1151,12)==="111010100011");
    at(6163,-1151,12,"∅","The second Queue is empty",
      "A zero left no child. The shorter twelve-cell band is the raw empty launch, six ticks after the writer.","Empty band");
  }
  const marked=hits.length>0;
  at(6255,-1066,19,"B′",marked?"The second child reaches its marked phase":"The marked band is absent",
    marked?"The second writer has generated a new one. Site −1056 is its head. The whole band is also visible at a single fixed address.":
      second?"Changing the second writer disrupts the comparison band. This diagnostic no longer has a valid marked launch.":
      "The second tape already ran out. At these same sites the nineteen-bit pattern is absent.","Generated B");
  at(end,-1066,19,"End",marked?"One match in the replay":"No match in the replay",
    "Every tick through 9,850 was scanned at the same nineteen sites. The two-stage connection still needs a way to feed the next input indefinitely.","Fixed band");
  return lesson(sim,p,events,edit,"A generated bit becomes a new input",
    "The moving launch checks label actual Queue steps. The final pattern scan stays at sites −1066 through −1048.",
    {second,hits,compareAt:6255,first:hits[0]??null});
}
