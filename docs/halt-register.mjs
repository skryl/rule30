// Queue operands drive a three-state register. Derive its western rail
// from the raw instruction letters. There is no outcome table in the seed.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {little,changes,lesson,taps,scan} from "./halt.mjs";
import {phase} from "./halt-lab.mjs";

export const plate=(p,n)=>Array.from({length:n},(_,i)=>phase(p+i)).join("");
export function invert(target,ticks){
  // Each BigInt is a reverse-time column in the frame moving right.
  // Prefix XOR reconstructs an entire adjacent column in log(ticks) shifts.
  function boundary(p){
    const seq=plateRay(p,ticks);
    return BigInt("0b"+seq+"0");
  }
  let a=boundary(124),b=boundary(125);
  const mask=(2n<<BigInt(ticks))-2n;
  const top=1n<<BigInt(ticks),shifts=[];
  for(let d=1;d<=ticks;d*=2)shifts.push(BigInt(d));
  const bits=Array.from(target);
  for(let i=bits.length-1;i>=0;i--){
    let x=((a|b)&mask)|BigInt(bits[i]);
    for(const d of shifts)x^=x<<d;
    bits[i]=x&top?"1":"0";
    b=a;a=x;
  }
  return bits.join("");
}
function plateRay(p,ticks){
  return Array.from({length:ticks},(_,i)=>phase(p-40*(ticks-i))).join("");
}

function controller(ops){
  const codes={s:"",c:little(117,7),m:"00"};
  let raw=plate(124-8034*ops.length,8034*ops.length);
  for(const c of [...ops].reverse()){
    const key=codes[c];
    raw=invert(raw,78)+plate(7,117-key.length)+key;
  }
  return raw;
}
const cache=new Map();
function prepare(ops,d,width,run){
  const key=run+ops;
  if(cache.has(key))return cache.get(key);
  const start=8-d-width;
  const west=invert(plate(124-width,width-2)+"00",d);
  const body=invert(controller(ops),run)+plate(124-40*run,run+8);
  const left=[...plate(116-39*d+start-143,143)].reverse().join("");
  const result={west:west+body,left,start};
  if(cache.size===12)cache.delete(cache.keys().next().value);
  cache.set(key,result);
  return result;
}

export function register(p){
  const three=p.mode==="qthree",run=three?23:20;
  if(three&&!/^[01]{3}\/[scm]{5,8}$/i.test(p.word))
    throw Error("Use three bits, then / and five to eight letters from s, c, m.");
  if(!three&&!/^[01]{2}\/[scm]{4,8}$/i.test(p.word))
    throw Error("Use two bits, then / and four to eight letters from s, c, m.");
  const [bits,ops]=p.word.toLowerCase().split("/"),[a,b,c]=[...bits].map(Number);
  const d=run+5434*ops.length,end=d+60,j=16+2717*ops.length;
  const {west,left,start}=prepare(ops,d,620,run);
  const payload=three?little(0x7d3a905f68n^BigInt(4096*a+32*b+c),39):little(0x3eb91e+64*a+b,22);
  const edit=[0,j],sim=packedOrbit(row(west+payload,start,left),end,-540,j+568,changes(p,edit));
  const first=scan(sim,-2,"0011");
  const events=[three?
    point(sim,0,j,13,[12,5,0],"Load","Three independent sites",
      "Read these taps from right to left. The first two use low for one. The third uses high for one. A flip edits only that last tap.","¬a · ¬b · c"):
    point(sim,0,j,7,[6,0],"Load","Two literal queue cells",
      "The two taps are six sites apart. All other cells are identical for the four inputs. The flip changes only the second tap.","Inputs")];
  const sum=sim.cell(run,j-6),carry=sim.cell(run,j-4),right=(three?c:b)^Number(!!p.flip);
  check(sum===(three?right:a^right)&&carry===(three?(1-a)*b*(1-right):a&right));
  const computed=three?
    point(sim,run,j-6,3,[0,2],"Test","Select the input 010",
      "The left indicator copies the last bit. The right one goes high exactly when the three input bits spell 010.","c · match"):
    point(sim,run,j-6,3,[0,2],"Add","The physical sum and carry",
      a+" + "+right+" gives a sum bit of "+sum+" and a carry of "+carry+". Two cells simultaneously encode one of three possible register states.","Sum · carry");
  events.push(computed);
  const names={s:"Swap A and B",c:"Cycle A, B, C",m:"Merge B and C"};
  const table={s:[1,0,2],c:[1,2,0],m:[1,2,2]},marks=["01","00","10"];
  let state=marks.indexOf(computed.value);
  const path=[state];
  for(let k=0;k<ops.length;k++){
    const t=run+78*(k+1),i=j-6-39*(k+1),op=ops[k];
    const before=state;
    state=table[op][state];path.push(state);
    const label=String.fromCharCode(65+before)+" to "+String.fromCharCode(65+state);
    const event=point(sim,t,i,3,[0,2],"Step "+(k+1),names[op],
      "Instruction "+op+" takes "+label+". Follow the indicators 39 cells west every 78 ticks. A is 01, B is 00 and C is 10.","Register");
    check(event.value===marks[state]);
    events.push(event);
  }
  events.push(point(sim,d,4,12,taps(12),"Arrive","At the output station",
    "The moving register has reached a fixed location. Only state A produces the stationary four-cell pattern.","Station"));
  check(first===(state===0?d+16:null));
  events.push(point(sim,first??end,-2,4,taps(4),first?"Alarm":"Quiet",
    first?"First 0011 at the origin":"This state never reports",
    first?"The receiver has checked all four bits at every tick since launch.":
    "State "+String.fromCharCode(65+state)+" leaves the register without a match. The proof rules out all later hits.","Sites −2 to 1"));
  const result=lesson(sim,p,events,edit,three?"Three taps feed a program":"A half adder feeds a program",
    three?"Six swaps leave the test unchanged. The first state reports 010. Other scripts change which inputs report.":
    "Four swaps leave the state unchanged and report the carry. Other scripts can select different outcomes.",
    three?{first,c:sum,match:carry,path}:{first,sum,carry,path});
  result.comparison=run;
  return result;
}
