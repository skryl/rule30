import {row,get} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const stripe=Array.from({length:42},(_,i)=>Number(0x3882a6fac39n>>BigInt(i)&1n));
const plate=(t,x)=>stripe[((10*x-t)%42+42)%42];

// Prepare the prefix before time zero. Undo one row at a time using
// nothing beyond two bits on the right and a 24-site material overlap.
function prepare(T,b,tail){
  const bits=[1],start=-1-24*T;
  for(let k=0;k<T;k++){
    for(let i=1;i<=23;i++)bits.push(plate(T-k,-1-24*k-i));
    let a=0,c=0;
    for(let j=0;j<bits.length;j++){
      const v=bits[j]^(a|c);
      c=a;a=v;bits[j]=v;
    }
  }
  const left=Array.from({length:21},(_,i)=>plate(0,start-1-i)).join("");
  return row(bits.reverse().join("")+"0".repeat(2*T+1)+b+tail+"1",start,left);
}
export function tide(p){
  if(!/^(?:[0-9]|[12][0-9]|3[0-2])\/[01]{1,12}$/.test(p.word))throw Error("Enter 0 to 32, a slash and 1 to 12 bits. Try 1/1101.");
  const [n,tail]=p.word.split("/"),b=p.state,c=+tail[0],T=42*n+24;
  const seed=prepare(T,b,tail);
  let mark=seed.start;
  while(get(seed,mark)===plate(0,mark))mark++;
  const sim=packedOrbit(seed,T+174,mark-T-340,T+500);
  const events=[],path=[mark],gates=[];
  const put=(...args)=>events.push(point(sim,...args));
  for(let t=0;t<T+174;t++){
    const j=path[t];
    check(sim.cell(t,j)!==plate(t,j));
    let k=j-1;
    while(sim.cell(t+1,k)===plate(t+1,k))k++;
    check(k<=j+23);
    path.push(k);
    if(t<T)check(!sim.cell(t,0));
    if(t>T&&plate(t,j-1)&&!plate(t,j)&&plate(t,j+1)){
      const inputs=sim.read(t,j+1,2),result=sim.cell(t+1,j+1);
      check(result===Number(inputs==="00")&&result===Number(k>j+1));
      gates.push({t,j,inputs,result});
    }
  }
  const first=T+1+b,next=path[T+1],loss=next;
  check(path[T]===-1&&next===(b?0:1+c)&&sim.read(T,-2,4)==="110"+b);
  check(sim.read(T+1,0,2)===""+(1-b)+(b|c)&&sim.cell(first,0)===1);
  put(0,T+1,2,[0,1],"In","Place the two bits "+b+c,
    "The first bit is at site "+(T+1)+", "+(T+1-mark).toLocaleString("en-US")+" cells from the initial left edge. The left background repeats every 21 cells.","Inputs");
  const mid=T/2;
  put(mid,path[mid]-1,3,[1],"Edge","The word starts at site "+path[mid],
    "This is the first cell that differs from the repeating material. Both settings of the remote bit have the same edge up to the encounter.","Edge");
  put(T,-2,4,[2,3],"NOR","The distant bit reaches site 1",
    "Site −1 is one. Sites 0 and 1 supply the inputs to NOR. No one has yet appeared at site 0.","Operands");
  put(T+1,0,2,[0,1],"Read",loss?"Shorten the word by "+loss:"Keep the same width",
    "Site 0 gives NOT b. Site 1 gives b OR c. The first disagreement is now at site "+next+". "+
    (b?"Site 0 is still dark.":"Site 0 lights for the first time."),"Output");
  put(T+2,0,1,[0],"Site 0",b?"First one at site 0":"One tick after the first report",
    "With initial bit "+b+" the first one occurred at tick "+first+". The fixed site distinguishes these two delays.","Site 0");
  const again=gates.find(g=>g.t>T+2&&g.result);
  check(again!==undefined);
  put(again.t,again.j+1,2,[0,1],"Next","Two new zero operands",
    "The boundary has reached another NOR. Its inputs come from the intervening Rule 30 evolution.","Operands");
  put(again.t+1,again.j+1,1,[0],"Out","The word shortens again",
    "This high output shortens the word by "+(path[again.t+1]-again.j-1)+". Every interval of 172 ticks contains such a gate. The remote preparation fixes only the earlier encounter.","NOR");
  return finish(sim,p,events,{span:86,tide:{T,path,first,loss,mark,again}});
}
