// The two variants differ only strictly to the left of the flipped bit.
// For the counter we prepare the entire dependency cone of the display.
import {row} from "./engine.mjs";
import {compassSeed} from "./compass.mjs";
import {arm,inverse,stock,compassFeedbackSeed} from "./compass_feedback.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join("");
const rev=s=>[...s].reverse().join("");
const head=rev((20123965+(2<<25)).toString(2)).padEnd(31,"0");
const reports={"010101011":"<","010111100":"=","110111100":">"};
const controls=new Map();

function extension(k,ops){
  const id=k+"/"+ops;
  if(controls.has(id))return controls.get(id);
  const src=compassSeed(ops,0),len=987+940*(1+ops.length);
  const prefix=rev(src.data.slice(0,-src.start));
  const target=seq(len-938,j=>prefix[j]??stock(-1-j));
  const bus="11110000"+seq(930,i=>stock(-1-i,57))+inverse(target,808,-930,57);
  const left=rev(inverse(arm(bus),4141*k+4,-1,0,1));
  if(controls.size>=12)controls.clear();
  controls.set(id,left);
  return left;
}

export function compareSeed(k,n,ops){
  const launch=-4141*k-1;
  const extra=ops?extension(k,ops):"";
  const start=launch-extra.length;
  const patch=extra+"0"+seq(606*n-launch-1,i=>stock(launch+i+1))+head;
  const left=seq(101,i=>stock(start-1-i-(ops?93:0)));
  const right=seq(101,i=>stock(606*n+31+i));
  return row(patch,start,left,right);
}

function continueCount(sim,events,tick,base,initial,commands){
  const visits=[];
  let count=initial;
  for(let i=0;i<=commands.length;i++){
    const t=tick+820*i,x=base-120*i;
    let d=0;
    while(d<202*(i+2)&&sim.cell(t,x+d)===stock(d))d++;
    const measured=d===3?0:(d+2)/202,op=1-sim.cell(t,x-1);
    check(measured===count&&sim.cell(t,x+3)===+(count===0)&&op===+(commands[i]??0));
    const next=op?+(measured===0):measured+ +(measured>0);
    const e=point(sim,t,x+d,1,[0],i,i?"Read the counter":"The bit starts the counter",
      `The first change from the background is ${d} sites past base ${x}. It marks count ${measured}. `+
      (i===commands.length?"The count is ready for another command.":`Command ${op} sends ${measured} to ${next}.`),"Count");
    e.value=String(measured);
    events.push(e);
    visits.push({t,x,measured,op,d});
    count=next;
  }
  return visits;
}

export function junction(p){
  const wired=p.mode==="eqcounter";
  const m=p.word.match(wired?/^([0-3])\/([0-5])\/([01]{1,6})$/:/^([0-3])\/([0-5])$/);
  if(!m)throw Error(wired?"Enter k from 0–3, n from 0–5 and one to six commands. Try 1/2/00101.":"Enter k from 0–3 and n from 0–5, separated by /. Try 1/2.");
  const k=+m[1],n=+m[2],ops=m[3];
  if(wired&&k>n)throw Error("The counter needs k ≤ n. Try 1/2/00101, or use Compare distances for either order.");
  const budget=4141*Math.min(k,n),seed=compareSeed(k,n,ops);
  const length=ops?.length??0,end=budget+(wired?842+820*length:4);
  const edit=[budget+4,3];
  const sim=packedOrbit(seed,end,wired?-696-120*length:-4141*k-550,606*n+1700,p.flip?new Map([edit]):undefined);
  const events=[],all=[0,1,2,3,4,5,6,7,8];
  let hit=0;
  while(hit<=budget&&!Object.hasOwn(reports,sim.read(hit,-1,9)))hit++;
  check(hit===budget);
  const order=reports[sim.read(hit,-1,9)];
  check(order===(k<n?"<":k===n?"=":">"));
  if(hit){
    events.push(point(sim,0,-4141*k-1,1,[0],"L","A single flipped bit",
      `Site ${-4141*k-1} holds a zero where the repeating pattern has a one. Its right edge travels one site right per tick. The other input begins at site ${606*n}.`,"Left bit"));
    for(let i=1;i*4141<hit;i++)events.push(point(sim,i*4141,-1,9,all,i,"One block closer",
      "Each side has traveled one unit. The same nine sites still show the undisturbed pattern. The detector has checked every tick.","Window"));
    events.push(point(sim,hit-41,-1,9,all,"41","One last westbound step",
      "The marker on the right can travel six more sites while the left signal travels 41. The bars below use one block on each side as the unit.","Window"),
      point(sim,hit-1,-1,9,all,"−1","Still waiting",
        "None of the three report words has appeared. Step forward once and watch the same nine sites.","Window"));
  }
  const report=point(sim,hit,-1,9,all,"Hit","First report",
    `${order==="="?"Both signals arrive together.":order==="<"?"The left signal arrives first.":"The right signal arrives first."} The next four ticks reduce these nine cells to one equality bit.`,"Order");
  report.value=`${k} ${order} ${n}`;
  events.push(report);
  for(let i=1;i<=4;i++){
    const last=i===4,width=9-2*i;
    events.push(point(sim,hit+i,-1+i,width,all.slice(0,width),last?"=":"+"+i,
      last?"Read equality at site 3":"Narrow the nine-cell window",
      last?(p.flip?"After this sample, a diagnostic copy flips site 3.":wired?"The counter will use this cell directly.":"One means equal. The row computed this bit using four applications of Rule 30."):
        `The ${width} highlighted cells are all that can still affect the equality bit. Each new cell uses three neighbors on the preceding row.`,
      last?"Equal":"Live cells"));
  }
  const bit=sim.cell(hit+4,3);
  check(bit===+(k===n));
  const visits=wired?continueCount(sim,events,hit+842,-146,bit^+p.flip,ops):[];
  return finish(sim,p,events,{span:90,edit,comparison:hit+842,meeting:{hit,k,n,order,visits,ops}});
}

export function port(p){
  const m=p.word.match(/^([3-9]|1[0-9]|2[0-9]|30)\/([01]{1,6})$/);
  if(!m)throw Error("Enter a count from 3 to 30 and one to six binary commands. Try 3/00101.");
  const c=+m[1],ops=m[2],d=p.state,q=Math.floor((c-3)/9),threshold=9*q+3;
  const seed=compassFeedbackSeed(d,q,c,ops);
  const L=2020*q+670,edit=[L+1,L],base=L-149;
  const sim=packedOrbit(seed,L+839+820*ops.length,-120*ops.length-550,202*c+2200,p.flip?new Map([edit]):undefined);
  const high=Number(c>threshold),raw=sim.cell(L+1,L),first=raw^Number(p.flip);
  check(sim.read(L,L-1,3)===d+"0"+high&&raw===(d^high));
  const events=[
    point(sim,0,202*c-2,1,[0],"C","A moving count",
      `This marker starts ${202*c-2} sites from the origin. The left input supplies switch ${d}. The receiver to its left is the same for any count tested against ${threshold}.`,"Marker"),
    point(sim,L,L-1,3,[0,1,2],"Test","A gate reads the old count",
      `The right bit asks whether ${c} exceeds ${threshold}. The left bit is ${d}. A zero in the middle makes Rule 30 take their XOR.`,"Three cells"),
    point(sim,L+1,L,1,[0],"XOR","Pass the XOR to a new counter",
      p.flip?"A copy flips just this site after the sample. Watch the new count switch.":"The value is a physical cell. The following register uses it as its starting count.","XOR"),
    point(sim,L+31,L-19,12,[0],"Path","The two paths separate",
      `The receiver reads a twelve-bit word, with the low bit first. The observed value ${first?3671:3526} selects the ${first?"east":"west"} path.`,"Path")
  ];
  check(parseInt(rev(events[3].raw),2)===(first?3671:3526));
  events[3].value=first?"East":"West";
  const visits=continueCount(sim,events,L+839,base,first,ops);
  return finish(sim,p,events,{span:104,edit,comparison:L+839,meeting:{visits,ops,threshold,old:c,gate:L}});
}
