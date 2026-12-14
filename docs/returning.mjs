// Computation in moving coordinates. A sample at ray j is always the
// ordinary physical cell at j+t. The full view can follow the same ray.
import {row} from "./engine.mjs";
import {rayOrbit} from "./ray.mjs";
import {point,finish} from "./program-trace.mjs";
import {extend} from "./target.mjs";
import {check} from "./readback.mjs";
import {headers,switchWords,switchPatch,switchTile} from "./controller-data.mjs";

const little=(x,n)=>[...x.toString(2).padStart(n,"0")].reverse().join("");
const change=(p,edit)=>p.flip?new Map([edit]):undefined;

export function switches(p){
  if(!/^[0-3][01]{3}(?:\/[0-3][01]{3}){0,7}$/.test(p.word))
    throw Error("Enter up to eight records like 3000/3110. Each has a digit 0–3 and three bits.");
  const code=p.word.split("/"),count=code.length+4;
  const records=code.concat(Array(26).fill("1001")).map(w=>[...w].map(Number));
  let x=0n,width=0;
  for(const [f,c,d,e] of records.slice().reverse()){
    x=extend(BigInt(34+e),width,6,5,x);
    x=extend(BigInt(switchWords[f][c]+d),width+6,18,11,x);
    width+=24;
  }
  const seed=row(little(x,width)+p.state,-width);
  const edit=[12,-6],sim=rayOrbit(seed,16*count,change(p,edit),-1024),events=[],trace=[];
  let canFlip=true;
  for(let i=0;i<count;i++){
    const [f,c,d,e]=records[i],t=16*i,j=-8*i,v=sim.cell(t,j);
    const a=d^(1-v),b=c^v,z=(f>>v)&1,second=a^(b|z),kept=second^Number(p.flip&&!i);
    const out=e^(b?a:z)^second^kept;
    if(!i){
      canFlip=!!(a||b||z);
      if(p.flip&&!canFlip)throw Error("The comparison needs a nonzero first triple. Choose a record starting with 3.");
    }
    check(!i?v===p.state:v===trace.at(-1).out);
    check(sim.read(t,j-18,2)===String(d)+c);
    check(sim.read(t+11,j-7,3)===String(a)+b+z&&sim.cell(t+11,j-13)===e);
    check(sim.cell(t+12,j-6)===second&&sim.cell(t+16,j-8)===out);
    trace.push({t,v,d,c,a,b,z,e,second,kept,out});
    events.push(point(sim,t,j-18,19,[18,0,1],"W"+(i+1),i<code.length?"Choose a destination":"Use the 1001 tail",
      `Input X = ${v} flips the ${v?"high":"low"} bit. The other bit stays the same. The old pair is ${d}${c}.`,"X · D · C"));
    events.push(point(sim,t+11,j-7,3,[0,1,2],"ABC","Use the high bit as an address",
      `B = ${b} selects ${b?"A":"Z"}. The selected bit meets a stored E = ${e}. The low bit A also takes a second write.`,"A · B · Z"));
    events.push(point(sim,t+12,j-6,1,[0],"U","Write to the low path again",
      `A XOR (B OR Z) gives ${second}. ${p.flip&&!i?"The diagnostic changes it now. ":""}The next input becomes ${out} four ticks later.`,"Second write"));
  }
  const t=sim.end;
  events.push(point(sim,t,-8*count,1,[0],"Out","The address chain continues",
    "All four trailing records were 1001. The common periodic background supplies this same command indefinitely.","Next X"));
  return finish(sim,p,events,{span:86,edit,comparison:16,trace,canFlip});
}


let background;
function contactSeed(x,h,d){
  const origin=26403;
  if(background===undefined){
    let v=extend(BigInt(headers[3]),origin-43,40,28);
    for(let i=0;i<9;i++)v^=(v>>1n)|(v>>2n);
    background=v;
  }
  let z=background;
  for(const [ray,bit] of [[-16,x],[-25696,1-h],[-25736,d]]){
    const mask=1n<<BigInt(origin+ray);
    z=bit?z|mask:z&~mask;
  }
  return row(little(z,origin+3),-origin);
}

export function contact(p){
  if(!/^[01]{3}$/.test(p.word))throw Error("Supply three input bits X, H and D.");
  const [x,h,d]=[...p.word].map(Number),r=-25736,f=d^h^Number(p.flip);
  const edit=[25,r+25],sim=rayOrbit(contactSeed(x,h,d),18005,change(p,edit),-26880);
  const events=[],put=(t,j,bit,id,title,info)=>{
    check(sim.cell(t,j+t)===bit);
    events.push(point(sim,t,j+t,1,[0],id,title,info,"Ray "+j));
  };
  put(0,-16,x,"X","Three input cells",`X is at site −16. The complement of H = ${h} starts at −25,696 and D = ${d} at −25,736.`);
  put(1,-16,1-x,"¬X","First link","A one-bit operation starts a long trip toward the target.");
  put(19,-42,1-x,"In","Receive the complement","The repeating structure will carry the signal across 642 links.");
  put(23,r,d,"D","Original target","The same right-moving path will receive both writes.");
  put(24,r,1-d,"¬D","Invert the target","The next tick combines this bit with H.");
  put(25,r,d^h,"F","First write","D XOR H is on the target path. The comparison changes just this cell now.");
  put(17949,-25656,x,"X","After 642 links","The original X is available close to the moving target.");
  put(17967,-25682,x,"In","Receive X","The late control sites are now approaching the target.");
  put(17968,r,f,"F","Recover the first write","The earlier value is back on exactly the same ray. The bit can change in between these two readings.");
  const controls=point(sim,17969,r+17969,52,[51,15,0],"Use","Two late controls",
    "X, H and the complement of the stored bit coexist. These three sites accept independent substitutions in the proof.","X · H · NOT F");
  check(controls.value===String(x)+h+(1-f));
  events.push(controls);
  put(17977,-25696,x^h,"XOR","The controls meet","X XOR H is now on the original control path.");
  put(17995,r+14,1-(x&h),"N","NAND of X and H","The NAND reaches a location fourteen sites ahead of the target.");
  put(18005,r,f^((1-x)&h),"G","Second write",
    "The new target is F XOR ((NOT X) AND H). With the original F this is exactly D XOR (X AND H), a controlled flip of D.");
  return finish(sim,p,events,{span:112,edit,comparison:17968});
}

function rippleWord(s){
  return (0x2eaeab&~11)|((s&4)<<1)|(s&3);
}

export function ripple(p){
  if(!/^(?:[1-9]|1[0-6])$/.test(p.word))throw Error("Choose one to sixteen returns.");
  const seed=row(little(rippleWord(p.state),22),-21);
  const sim=rayOrbit(seed,256*(+p.word)),events=[];
  let state=p.state;
  for(let t=0;t<=sim.end;t+=256){
    const a=state>>2,b=state>>1&1,c=state&1;
    check(sim.read(t,t-21,22)===little(rippleWord(state),22));
    const next=4*(1-a)+2*(b^(1-a))+(c^((1-a)&b));
    events.push(point(sim,t,t-21,4,[3,1,0],t/256,"Three bits on return",
      `A flips. A zero in A flips B as well. When AB is 01, C also flips. The next triple is ${next.toString(2).padStart(3,"0")}.`,"A · B · C"));
    state=next;
  }
  return finish(sim,p,events,{span:88,center:t=>t-18});
}


export function dyadic(p){
  if(!/^(?:[0-9]|[1-9][0-9]|1[01][0-9]|12[0-7])$/.test(p.word))throw Error("Choose a launch from 0 to 127.");
  const start=12+256*(+p.word),end=start+5376;
  const sim=rayOrbit(row(switchPatch+"1",-155,switchTile),Math.max(end,21516));
  const rays=[-18,-20,-21,-24,-27,-28,-31];
  const bit=(t,j)=>sim.cell(t,t+rays[j]);
  const chain=[],events=[point(sim,0,-31,32,[13,11,10],"In","The row stays fixed",
    "Changing the launch number changes when you start reading. The same initial row runs through all launches.","Three initial sites")];
  let t=start;
  for(let i=0;i<3;i++){
    const j=2*i,step=256*4**i;
    const table=[];
    // Measure the gate's fixed polarity from four phases of this trajectory.
    for(let k=0;k<4;k++){
      const v=t-256*(+p.word)+256*(+p.word%4**i)+k*step;
      table[2*bit(v,j)+bit(v,j+1)]=bit(v+step,j+2)^bit(v,j+2);
    }
    const alpha=table[0]^table[1],beta=table[0]^table[2],gamma=table[0]^(alpha&beta);
    check(table.length===4&&Array.from(table).every((v,k)=>v===(gamma^((alpha^(k>>1))&(beta^(k&1))))));
    const x=bit(t,j),b=bit(t,j+1),z=bit(t,j+2),out=bit(t+step,j+2);
    check(out===(z^gamma^((x^alpha)&(b^beta)))&&(!i||chain.at(-1).out===x));
    const formula=`Z${gamma?" XOR 1":""} XOR (${alpha?"¬":""}X AND ${beta?"¬":""}B)`;
    chain.push({t,x,b,z,out,formula,step});
    const l=rays[j+2];
    events.push(point(sim,t,t+l,rays[j]-l+1,[rays[j]-l,rays[j+1]-l,0],"G"+(i+1),i?"The target becomes X":"A controlled flip",
      `${i?"X is the last result, at the same site and tick. ":""}The new target is ${formula}. It becomes ${out} after ${step} ticks.`,"X · B · Z"));
    t+=step;
  }
  events.push(point(sim,t,t+rays[6],1,[0],"Out","Another target is ready",
    "The next operation would take 16,384 ticks. Each stage takes four times as long. The proof continues this chain without bound.","Result"));
  return finish(sim,p,events,{span:92,center:t=>t-22,lead:Math.max(0,start-36),chain});
}
