// The two decoded machines share their 46-tick pulse source.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {low,high} from "./equity.mjs";

const P=46,D=[6,7,9,10,13,14,16,20];
function prepare(x,refund){
  let a=0;
  for(let i=1;x>>i;i++)if(x>>i&1)a+=i;
  const tag=refund?4*((x+1)>>2)+2*Number(x>=3):2*a+Number(a>0);
  const data=high.slice(33)+low.repeat(tag+2)+high,t=P*x;
  const source=packedOrbit(row(data,33,"0",low),t,33-t,32+t+data.length);
  return row(source.read(t,33-t,data.length+2*t),33-2*t,"0",low);
}
function scan(sim,start){
  for(let d=1;d<=D.at(-1);d++){
    const t=start+(d>>1);
    if(sim.cell(t,t+33-d)!==Number(d%2===0)){
      const j=D.indexOf(d);
      check(j>=0);
      return j;
    }
  }
  throw Error("The contact left the displayed range.");
}
const bits=x=>x.toString(2);
export function slots(p){
  if(!/^(?:[0-9]|1[0-5])$/.test(p.word))throw Error("Choose a reservation number from 0 through 15.");
  const refund=p.mode==="reclaim",h=+p.word,x=2*h+1;
  const seed=prepare(x,refund),j=bits(x+1).length-bits(x+1).lastIndexOf("1")-1;
  const offset=refund?92*(1-h%2):0,dist=refund?D[1]:D[j];
  const at=offset+P+Math.ceil(dist/2),edit=[at,at+33-dist];
  const comparison=offset+P+(P<<(refund?1:j))+(dist>>1);
  const end=refund?460:46*224;
  const sim=packedOrbit(seed,end,-140,end+220,p.flip?new Map([edit]):undefined);
  const events=[],stages=[],records=[];
  const put=(...args)=>events.push(point(sim,...args));
  let t=0,mask=x;
  for(let i=0;i<(refund?5:3);i++){
    const u=t+P,reads=[[t,"Occupied · "+bits(mask)]];
    check(sim.cell(t,t+27)===1&&scan(sim,t)===0);
    put(t,t+24,4,[3],"Z","Start with bitmap "+bits(mask),
      "The equality bit is high. Look for the first free slot, reading the bitmap from the low end. Slot zero stays occupied.","Equal");
    if(t===offset+(P<<(refund?1:j))){
      const value=sim.cell(comparison,comparison+33-dist);
      put(comparison,comparison+33-dist,1,[0],"Back","Read the earlier write",
        p.flip?"The one-cell edit reverses the contact. Stop decoding here. The edited future need not represent a valid bitmap.":
        refund?"The released slot supplies one. This scan stops at slot one and writes it back to occupied.":
        "The scan passes the previously occupied slot. It has to look farther for a free one.","Probe");
      if(p.flip){
        stages.push({t,after:comparison,reads:[[t,"Diagnostic copy"]],tag:"Probe",result:value});
        break;
      }
      reads.push([comparison,"Probe · "+value]);
    }
    const addr=scan(sim,u),d=D[addr],when=u+Math.ceil(d/2);
    check((mask&((1<<(addr+1))-1))===(1<<addr)-1);
    check(!sim.cell(when,when+33-d));
    if(refund&&addr>1){
      check(sim.cell(u+4,u+30)===1);
      put(u+4,u+30,1,[0],"Free","Free slot one",
        "The release writes a one on ray 26. The next scan will visit this record again.","Free");
      reads.push([u+4,"Release · 1"]);
    }
    put(when,when+33-d,1,[0],"W"+addr,"Occupy slot "+addr,
      "The scan writes zero at distance "+d+". "+
      (refund?(addr>1?"Lower positive slots are released.":"No lower positive slots need releasing."):
      "This starts a countdown of "+addr+" before the next allocation."),"Write");
    reads.push([when,"Allocate · "+addr]);
    const after=t+(refund?92:P<<addr);
    if(!refund){
      let k=addr,s=u;
      while(k){
        check(!sim.cell(s,s+27)&&scan(sim,s)===k);
        s+=P<<(k-1);k--;
        if(k)put(s,s+24,4,[3],"−1",k+" left to count",
          "The amounts are still different. V grows by one. This visit lasts "+(P<<(k-1))+" ticks.","Equal");
      }
      check(s===after);
    }
    mask=refund?mask+2:mask|(1<<addr);
    records.push({t,addr,after,mask});
    stages.push({t,after,reads,tag:"Slot "+addr,result:bits(mask)});
    t=after;
  }
  if(!p.flip)put(t,t+24,4,[3],"Next","The amounts agree again",
    "The new occupancy word is "+bits(mask)+". Another scan can start.","Equal");
  return finish(sim,p,events,{span:82,edit,comparison,slots:{refund,records},
    schedule:["Which slot is free?",stages,
      "Each tile shows the occupied slots at the next allocation. Read from right to left, starting at slot zero."]});
}
