import {row,GATES} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {program} from "./commands.mjs";
import {gate,check,hold,runCommands} from "./readback.mjs";
import * as data from "./controller-data.mjs";

const block="0100110",little=x=>[...x.toString(2)].reverse().join("");
const pack=(n,x)=>block.repeat(n)+little(x);
const site=i=>1+7*i;

// Count complete blocks directly from the orbit every four ticks.
function steps(sim,end,initial){
  const trace=[];
  for(let t=0;t<=end;t+=4){
    const prev=trace.at(-1),max=(prev?.d??initial)+3;
    let d=0;
    while(d<=max&&sim.read(t,site(d),7)===block)d++;
    const x=site(d),p=sim.cell(t,x);
    check(d<=max&&(prev?prev.p?d===prev.d-1:d>=prev.d:d===initial));
    const stop=sim.read(t,0,2)==="01";
    check(stop===(p===1&&d===0));
    trace.push({t,d,x,p,stop,raw:sim.read(t,x,13),delta:prev?d-prev.d:0});
    if(stop)break;
    for(let j=1;j<4&&t+j<=end;j++)check(sim.read(t+j,0,2)!=="01");
  }
  return trace;
}

function countPoint(sim,e){
  const change=e.delta>0?"+"+e.delta:String(e.delta).replace("-","−");
  const text=`${e.d} complete ${e.d===1?"block precedes":"blocks precede"} the payload. At site ${e.x} a ${e.p} ${e.p?"will consume one block next pass.":"lets all blocks survive this pass."}`;
  const result=point(sim,e.t,1,e.x+6,[e.x-1],e.t?change:"In",e.t?"Count "+change:"Initial count",text,"Count");
  result.value=String(e.d);
  return result;
}

export function counter(p){
  const sample=p.mode==="unary",aux=p.mode==="counterflip",released=aux||p.mode==="handoff";
  let d=1,g=0,h=0;
  if(sample){
    if(!/^(?:[0-9]|1[0-2])$/.test(p.word))throw Error("Choose a starting count from 0 through 12.");
    d=+p.word;
  }else{
    const format=aux?/^[0-9A-F]$/i:released?/^[0-9A-F]\/[0-9A-F]$/i:/^[0-9A-F]\/[0-9A-F]\/(?:[0-9]|1[0-2])$/i;
    if(!format.test(p.word))throw Error(aux?"Choose one gate, 0 through F.":released?"Choose two gates, for example 6/8.":"Enter two gates and a count from 0 through 12, like 6/8/3.");
    g=parseInt(p.word[0],16);
    h=aux?g:parseInt(p.word[2],16);
    if(!released)d=+p.word.slice(4);
  }
  const a=p.state>>1,b=p.state&1,u=gate(g,a,b),m=1-u,q=gate(h,a,b);
  const x=sample?data.blockSample:data.unary[g][h]|(a<<15)|(b<<16);
  if(released)return release(p,x,u,q,aux);
  const horizon=sample?336:160,seed=row(pack(d,x),1,"0110010");
  const sim=packedOrbit(seed,horizon,-550,800);
  const counts=steps(sim,horizon,d),events=[];
  const last=counts.at(-1);
  for(const e of counts){
    if(e===last||e.t&&!e.delta)continue;
    events.push(countPoint(sim,e));
  }
  if(!sample){
    events[0].info=`The inputs ${a} and ${b} are at sites ${16+7*d} and ${17+7*d}. ${GATES[g].name} chooses the signed update. ${GATES[h].name} supplies the other bit.`;
    check(counts[1].d===d+1&&last.stop===(!d&&!!u));
  }else check(last.t===([4,92,264,308][d]??336)&&last.stop===(d<4));
  if(last.stop){
    events.push(point(sim,last.t,0,2,[0,1],"Hit","Subtract at zero",
      "No complete block remains and the next payload bit requests subtraction. This is the first tick with 01 at the detector.","Detector"));
  }else{
    check(!last.p&&data.zone.includes(parseInt([...last.raw.slice(1)].reverse().join(""),2)));
    if(!sample){
      check(counts[30].d===d+1-2*u);
      const k=d-u;
      for(let t=121;t<160;t+=4){
        const phase=(t-121)%8===0,bit=q^Number(phase),pos=3+7*k;
        const e=point(sim,t,pos,6,[m?5:0],phase?"¬Q":"Q","Read the selected bit",
          `The count has settled at ${last.d}. Site ${pos+4} selects site ${pos+5*m}. The selected bit alternates between NOT Q and Q every four ticks.`,
          phase?"NOT Q":"Q");
        check(+e.value===bit&&sim.cell(t,pos+4)===m&&sim.cell(t,pos+5*(1-m))===1);
        events.push(e);
      }
    }
    events.push(point(sim,last.t,last.x,13,[0],"Safe","Silent forever",
      `After the ${last.d} surviving blocks, this payload is in a closed set. It keeps changing but can never subtract again. The two-site detector stays silent.`,"Payload bit"));
  }
  return finish(sim,p,events,{span:112,counts,first:last.stop?last.t:null,locked:last.stop?null:last.t});
}

// Release exactly once. The clock and count are both part of the initial row.
function release(p,x,u,q,diagnostic){
  const m=1-u,ops=diagnostic?"-":"1?",k=diagnostic?[138,2+14*m]:undefined;
  const commands=hold(40).concat(data.blockRead,program(ops),data.blockEnd);
  const input=BigInt("0b"+[...pack(1,x)].reverse().join(""));
  const {sim,put,first,finishRun}=runCommands(p,commands,input>>1n,k);
  const counts=steps(sim,160,1);
  check(counts[1].d===2&&counts[30].d===2*m&&counts.at(-1).d===2*m);
  check(put(0,23,2,[0,1],"AB","Start at one",
    "Sites 1 through 7 encode one unit. The payload holds both gates and the two input bits. The first pass adds a second block.","Inputs")===p.state.toString(2).padStart(2,"0"));
  put(4,1,14,[0,7],"+1","Two blocks","Both blocks read 0100110 in physical order. Watch which of them survive.","Block starts");
  put(120,1,21,[0,7,14],"D",`Count ${2*m}`,
    "A high first gate has consumed two blocks. A low first gate preserves both. The second gate remains readable at the selected site.","Sites 1, 8, 15");
  if(diagnostic){
    check(put(k[0],k[1],1,[0],"Edit","One cell controls the report",
      "The comparison changes only this bit after sampling it. The signed update and the resulting count stay the same.","Control")==="0");
  }
  const q1=q^Number(p.flip),pos=3+12*m;
  check(+put(157,pos,1,[0],"Q","Read the second result",
    `The second bit is ${q1}. A one reports during release. Otherwise the count returns as a bit in the accumulator.`,"Q")===q1);
  put(160,1,21,[0,7,14],"Go","Release the count","The pulse train on the left starts the transfer to site 2. The clock changes after this point.","Block starts");
  if(q1)check(first===(m?205:182));
  else{
    check(+put(205,2,1,[0],"M","Count becomes an operand",
      diagnostic?"The register holds one exactly for count two. A clear will erase it.":"The register holds one exactly for count two. The next instruction applies NAND with 1.","Count is two")===m);
    const v=+put(305,2,1,[0],"Out","Read the new register",
      diagnostic?"The clear has finished. The test will see zero.":"The new value now goes to the 01 test.",diagnostic?"After clear":"NAND");
    check(v===(diagnostic?0:1-m)&&first===(v?306:null));
  }
  return finishRun({counts,comparison:157});
}
