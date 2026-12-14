// A selected Gray digit returns as a raw selector for the opposite word.
// This experiment uses the empty payload, so the reference header is 11.
import {row} from "./engine.mjs";
import {rayOrbit} from "./ray.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const P=32,phase=n=>(n+1)*(2*n+3);
const address=n=>31-Math.clz32((n+1)&-(n+1));
const name=j=>"XY"[j%2]+Math.floor(j/2);
function words(n){
  const g=n^(n>>1),v=[0,0];
  for(let i=0;g>>i;i++)v[i%2]|=((g>>i)&1)<<(i>>1);
  return v.join("/");
}
function evolve(w,t){
  for(let i=0;i<t;i++)w^=w>>1n|w>>2n;
  return w;
}
const depth=64,head=3n<<64n;
const h=Array.from({length:7},(_,k)=>{
  const mark=evolve(head,P*(1<<k))^head;
  check(mark>0n&&mark<head);
  return depth+1-mark.toString(2).length;
});
const raw=j=>h[0]-h[j];
function gate(j){
  const t=P*(phase((1<<j)-1)%(1<<(j+2)))+1;
  const z=evolve(3n<<BigInt(h[j+1]),t),rest=z>>1n;
  const gap=(rest&-rest).toString(2).length;
  check(gap>0&&gap<=2&&gap<=raw(j)-raw(j+1));
  return {target:raw(j+1),select:raw(j+1)+gap,sign:Number(z&1n)};
}
function encode(n){
  const time=P*phase(n)+1;
  const src=evolve(3n<<BigInt(2*time),time);
  return row([...src.toString(2).padStart(2*time+2,"0")].reverse().join(""),h[0]-2*time);
}
// Five raw taps identify the rank modulo 32. The same decoder applies
// at each displayed command and is independent of the initial pair.
const table=new Map(Array.from({length:32},(_,n)=>{
  const x=evolve(head,P*(phase(n)%32)+1);
  const code=h.slice(0,5).map(d=>Number(x>>BigInt(depth-d)&1n)).join("");
  return [code,n];
}));
function read(sim,t){
  const code=h.slice(0,5).map((_,k)=>sim.cell(t,t+raw(k))).join("");
  return table.get(code);
}
export function gray(p){
  if(!/^[0-3]\/[0-3]$/.test(p.word))throw Error("Enter X/Y from 0/0 to 3/3. Try 2/0 for a longer return.");
  const n=Array.from({length:16},(_,k)=>k).find(k=>words(k)===p.word);
  const digit=address(n),f=gate(digit),back=1<<digit;
  const tick=k=>P*(phase(n+k)-phase(n)),arrival=tick(back);
  const edit=[1,1+f.target],count=p.flip?back+1:Math.max(8,back+1);
  const sim=rayOrbit(encode(n),tick(count-1)+1,p.flip?new Map([edit]):undefined);
  const events=[],stages=[],put=(...args)=>events.push(point(sim,...args));
  const written=sim.cell(1,1+f.target),received=sim.cell(arrival,arrival+f.target);
  check(received===(written^f.sign^Number(p.flip)));
  for(let k=0;k<count;k++){
    const t=tick(k);
    if(p.flip&&k>0){
      if(k!==back)continue;
      const r=t+f.target,adjacent=sim.cell(t,r-1);
      check(sim.cell(t+1,r)===(adjacent^received));
      put(t,r-1,2,[1],"Back","The edited bit returns",
        `The decision at ${name(digit+1)} is now ${received}. The scan ${received?"stops here":"continues past it"}. The edited row may no longer encode a valid word pair.`,"Stop bit");
      put(t+1,r,1,[0],"XOR","The neighboring cell uses the bit",
        `The two input cells were ${adjacent} and ${received}. The rule adds them by XOR. Restore the ordinary run to compare this step.`,"XOR");
      stages.push({t,after:t+1,tag:"Read",reads:[[t,"Returned "+received]],result:sim.cell(t+1,r)});
      continue;
    }
    const actual=read(sim,t);
    check(actual===n+k);
    const j=address(actual),g=gate(j),r=t+g.target;
    const value=sim.cell(t,r),result=sim.cell(t+1,r+1),bit=value^g.sign,newBit=result^g.sign;
    check(sim.cell(t,t+g.select)===1&&value!==result);
    const incoming=words(actual),out=words(actual+1);
    check(bit===((actual^(actual>>1))>>j&1));
    const where=k===back?`The bit written at tick 1 has returned as ${received}. It ${received?"selects ":"passes "}${name(digit+1)}. `:"";
    const selectors=Array.from({length:j+1},(_,i)=>raw(i)-g.target);
    put(t,r,1-g.target,k===back?[f.target-g.target]:selectors,k===back?"Back":"S"+(k+1),incoming+" selects "+name(j),
      where+(k===back?"Only this returned bit is highlighted. ":
        `The scan reads the green flags from right to left. Its first 1 selects ${name(j)}. `)+
      "All other logical bits keep their values.",k===back?"Stop bit":"Stop flags");
    put(t+1,r+1,1,[0],name(j),`Write ${name(j)}`,
      `The raw cell flips from ${value} to ${result}. The logical bit goes from ${bit} to ${newBit}. `+
      (p.flip?"The diagnostic flips this one cell after sampling.":`The new pair is ${out}.`),"Raw write");
    stages.push({t,after:t+1,tag:name(j),reads:[[t,"X/Y = "+incoming]],result:out});
  }
  return finish(sim,p,events,{span:72,center:t=>t-8,edit,comparison:arrival,
    gray:{digit,written,received,arrival},
    schedule:["Follow the selected digit",stages,p.flip?
      "The first tile shows the intended pair before the diagnostic edit. The second shows the raw XOR.":
      "Each tile shows X/Y after one command. The bright flag selects the only digit that changes."]});
}
