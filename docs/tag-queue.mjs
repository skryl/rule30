// A cyclic tag run with an external observer. Only the seed compiler uses
// the initial tape. The observer reads the program and all waits from cells.
import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {rayOrbit} from "./ray.mjs";
import {check} from "./readback.mjs";

const P=256,limit=2048*P,headers=["1101","0100","1111"];
function compile(tape,header){
  let rank=0;
  for(const bit of [...tape].reverse())rank=8*rank+4+2*Number(bit);
  const seed=row("1"+header+"1"),t=(rank+1)*P+1;
  // A suffix moving right one site per tick is closed under Rule 30.
  return row(rayOrbit(seed,t).read(t,t-512,518),-512);
}
const calibration=new Map();
function distances(header){
  if(calibration.has(header))return calibration.get(header);
  const sim=rayOrbit(row("1"+header+"1"),limit+1,undefined,-96);
  const taps=[];
  for(let t=P;t<=limit;t*=2){
    let d=3;
    while(!sim.cell(t+1,t+1-d))d++;
    taps.push(d);
  }
  calibration.set(header,taps);
  return taps;
}
function observe(sim,start){
  const header=sim.read(start+31,start+32,4),d=distances(header);
  const band=(t,j)=>sim.read(t,t+1-d[j],d[j]-2);
  const clear=j=>"0".repeat(d[j]-3)+"1";
  const cell=(t,j)=>sim.cell(t,t-d[j]);
  function wait(t,j,target=clear(j)){
    for(t+=P;t<=limit;t+=P)if(band(t,j)===target)return t;
    return null;
  }
  function pop(t){
    const j=d.findIndex((_,i)=>cell(t,i));
    check(j>=0&&band(t,j)===clear(j));
    const first=wait(t,j);
    if(first===null)return null;
    if(!cell(first,j+1))return {j,first,end:first,symbol:"1"};
    const end=wait(first,j+1);
    if(end===null)return null;
    return {j,first,end,symbol:cell(end,j+2)?"empty":"0"};
  }
  const head=pop(start);
  if(!head)return null;
  const phase=(head.j/3)%2,count=+header[2*phase]+2*header[2*phase+1];
  let end=head.end,k=0,saved="",scan=[];
  if(head.symbol==="1"&&count){
    for(;;){
      const next=pop(end);
      if(!next)return null;
      scan.push(next);
      end=next.end;
      if(next.symbol==="empty"){k=next.j;break;}
    }
    for(let m=2;m<count;m++){
      end=wait(end,k+1);
      if(end===null)return null;
    }
    saved=band(head.end,k);
    end=wait(end,k,saved);
    if(end===null)return null;
  }
  return {start,header,d,phase,count,head,scan,k,saved,end};
}

export function tagqueue(p){
  if(!/^[01]{1,2}$/.test(p.word))throw Error("Enter one or two bits as the initial tape.");
  const sim=rayOrbit(compile(p.word,headers[p.state]),limit);
  const events=[],steps=[],stages=[];
  const put=(...args)=>events.push(point(sim,...args));
  put(0,0,6,[0,5],"In","Initial tape "+p.word,
    "The six cells at the right edge travel with a finite patch. The initial tape determines its starting phase. Both infinite tails are blank.","Edge");
  let t=0,tape=p.word;
  while(t+31<=limit){
    const step=observe(sim,t);
    if(!step)break;
    steps.push(step);
    const {header,d,head,phase,count,end,scan,saved,k}=step;
    const {first,j,symbol}=head,stopped=symbol==="empty",append=saved?String(count-2):"";
    const reads=[[t+31,"Entry "+phase+" · "+(count?count-2:"empty")]];
    check(symbol===(tape[0]??"empty")&&phase===(steps.length-1)%2);
    put(t+31,t+32,4,[2*phase,2*phase+1],"P"+phase,"Read program entry "+phase,
      "The moving header is "+header+". Read the low bit first. "+
      (count?"This entry appends "+(count-2)+" if the head is one.":"This entry appends nothing."),"Entry");
    if(first!==head.end)put(first,first-d[j+1],1,[0],"Test","The first probe reads one",
      "The tape could start with zero or already be empty. Wait for a second clear band.","Probe");
    const tap=d[j+(first===head.end?1:2)],width=saved?saved.length:tap-1;
    put(head.end,head.end-width-1,width,[width+1-tap],"H"+steps.length,
      stopped?"The queue is empty":"Read "+symbol+" from "+tape,
      stopped?"Two high probes at a command boundary mean the tape has ended. An empty test inside a search has a different role.":
      saved?"A low probe means one. The observer keeps this "+width+"-cell band for a later comparison. It will append "+append+".":
      "Remove the head and advance to the next instruction. This command has no append.", "Probe");
    reads.push([head.end,"Head · "+symbol]);
    for(const probe of scan){
      const u=probe.end,dist=d[probe.j+(probe.symbol==="1"?1:2)];
      put(u,u-dist,1,[0],"Find",probe.symbol==="empty"?"End of the surviving tape":"Pass over "+probe.symbol,
        "The observer is searching for the end. An empty reading during this search does not halt the program.","Search");
    }
    if(saved){
      const u=scan.at(-1).end;
      reads.push([u,"End at address "+k]);
      check(saved===sim.read(end,end-width-1,width));
      put(end,end-width-1,width,[width-1],"Back","Append "+append+" and restart",
        "The "+width+"-cell band matches the saved strip for the first time after the required clearances. The observer now starts another search.","Band edge");
    }
    tape=tape.slice(1)+append;
    stages.push({t,after:end,tag:"Step "+steps.length,reads,result:stopped?"Halt":tape||"Empty"});
    t=end;
    if(stopped)break;
  }
  check(steps.length>0);
  const halt=steps.at(-1).head.symbol==="empty";
  return finish(sim,p,events,{span:84,center:t=>t-19,tagqueue:{steps,halt},
    schedule:["Tape after each command",stages,halt?
      "The last tile is the empty test at a command boundary. The observer uses earlier rows to identify these boundaries.":
      "Playback shows complete commands through tick 524,288. No halt was observed in this interval."]});
}
