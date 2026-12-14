import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const source=row("10011101100",0,"0","0000010111"),P=24;
function prepare(rank){
  const t=P*(rank+1),len=2*t+11,run=packedOrbit(source,t,-t,t+10);
  return row(run.read(t,-t,len),-2*t,source.left,source.right);
}
const ones=n=>n.toString(2).split("1").length-1;
const amounts=a=>a.map(ones).join("/");
// Calibrate the first nine addresses on the unprogrammed source.
function reader(){
  const sim=packedOrbit(source,256*P,-40,256*P);
  const ref=(n,d)=>sim.cell(n*P,n*P-d);
  const D=Array.from({length:9},(_,i)=>{
    let d=1;
    while(!ref(1<<i,d))d++;
    return d;
  });
  return (s,t)=>{
    const i=D.findIndex(d=>s.cell(t,t-d));
    check(i>=0);
    const k=i>>1,h=1<<(2*k),x=D[2*k+1],y=D[2*k+2];
    const tag=s.cell(t,t-y),mode=ref(h,y)^ref(3*h,y),arm=s.cell(t,t-x)^ref(h,x);
    const bank=i%2?mode:tag^ref(3*h,y);
    const up=i%2?(tag^ref(2*h,y))&mode:Number(!(arm?bank:(tag^ref(h,y))&mode));
    return {k,bank:bank^(k%2),up};
  };
}
function initial(rank){
  const words=[0,0];
  // In this displayed range the first four slots have the second
  // polarity of the path table. Higher slots start empty.
  for(let k=0;rank;k++,rank>>=2){
    const v=[0,2,0,1,1,0,2,0][rank%8];
    words[k%2]|=(v&1)<<k;
    words[1-k%2]|=(v>>1)<<k;
  }
  return words;
}

export function walk(p){
  if(!/^[0-7]$/.test(p.word))throw Error("Choose a block from 0 through 7.");
  const rank=32*Number(p.word)+3,read=reader(),words=initial(rank);
  const edit=[2,-2],comparison=144;
  const sim=packedOrbit(prepare(rank),12*P,-130,12*P+130,p.flip?new Map([edit]):undefined);
  const events=[],stages=[],steps=[];
  const put=(...args)=>events.push(point(sim,...args));
  for(let t=0;t<=12*P;t+=P){
    const pair=sim.read(t,t-6,2).split("").reverse().join("");
    if(t===0||!p.flip)check(pair===""+(words[0]&1)+(words[1]&1));
    const reading=t===120?"The selector on ray −4 is "+sim.cell(t,t-4)+". It chooses which of these two zeros will change.":
      t===144?"The selected low pair is now "+pair+". Compare the other run to see how the earlier write changed this decision.":
      "X₀ and Y₀ are the two low records, read from right to left.";
    if(p.flip&&t){
      put(t,t-6,3,[1,0],"Low","Observe the diagnostic copy",reading,"X₀ Y₀");
      if(t===comparison)break;
    }else{
      const {bank,k,up}=read(sim,t);
      const label=(up?"Set ":"Clear ")+("XY"[bank])+k;
      check((words[bank]>>k&1)!==up);
      const before=amounts(words);
      put(t,t-6,3,[1,0],"Low",before+(t===12*P?"":" · "+label),reading,"X₀ Y₀");
      if(t===12*P)break;
      words[bank]^=1<<k;
      if(!p.flip){
        check(amounts(initial(rank+t/P+1))===amounts(words));
        stages.push({t,after:t+P,tag:label,reads:[[t,"Start · "+before]],result:amounts(words)});
        steps.push({t,bank,k,up,pair});
      }
    }
    if(!t)put(2,-2,1,[0],"Write","Write the selector record",
      "The scan writes zero. The diagnostic copy flips this one cell after sampling it.","Record");
    if(t===96)put(98,94,1,[0],"Back","The next scan reads the record",
      p.flip?"The edited record stops the scan here.":"The zero allows the scan to proceed to a higher address.","Record");
  }
  if(p.flip)for(let t=0;t<comparison;t+=P){
    stages.push({t,after:t+P,tag:"Low pair",reads:[[t,"Diagnostic · X₀ Y₀"]],
      result:sim.read(t+P,t+P-6,2).split("").reverse().join("")});
  }
  return finish(sim,p,events,{span:80,edit,comparison,walk:{rank,steps},
    schedule:["One amount changes by one",stages,p.flip?
      "The diagnostic copy shows raw cells only. No amounts are assigned to the edited future.":
      "The two amounts count occupied records in each bank. The highlighted pair shows only their lowest bits."]});
}
