import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import * as data from "./controller-data.mjs";

const check=ok=>{if(!ok)throw Error("A target did not reach the next gate.");};
const tick=x=>x^((x>>1n)|(x>>2n));
const low=k=>(1n<<BigInt(k))-1n;
const little=(x,n)=>[...x.toString(2).padStart(n,"0")].reverse().join("");

// Invert a digit scan with a known incoming carry. Reuse one buffer.
function undo(w,key,i=0){
  for(;i<w.length;i++){
    const u=w[i];
    w[i]=data.inverse[key][u];
    key=u;
  }
}
function back(word,keys){
  const buf=Uint8Array.from(word,Number);
  for(let i=keys.length-1;i>=0;i--)undo(buf,+keys[i]);
  return buf.join("");
}
function encode(records,x,periodic){
  let word=data.commands[1].repeat(periodic?1:2);
  for(const [b,d] of records.slice().reverse()){
    const target=data.relays[d]+back(word,data.route);
    word=data.commands[3-2*b]+back(target,data.path);
  }
  const digits=Uint8Array.from("23"+(2+x)+word.slice(1,periodic?241*records.length+1:undefined),Number);
  let z=0n;
  for(let i=0;i<digits.length;i++){
    const v=digits[i];
    z=(z<<2n)|BigInt(2*(v&1)+(v>>1));
    undo(digits,0,i);
  }
  return {z,length:2*digits.length};
}

// Recover a prefix of the infinite continuation from its two time
// columns. The XOR of a column's controls determines its initial bit.
// When rest is supplied it fixes the following record's actual cells.
export function extend(head,extra,width,ticks,rest=null){
  let a=0n,b=0n,u=head;
  const time=low(ticks),space=low(width),shift=BigInt(width-1);
  for(let i=0n;i<ticks;i++){
    a|=(u&1n)<<i;b|=((u>>1n)&1n)<<i;
    u=tick(u);
  }
  let delay=head&space,v=head;
  for(let i=extra-1;i>=0;i--){
    const control=a|b;
    let parity=control;
    for(let j=1n;j<ticks;j*=2n)parity^=parity>>j;
    const bit=(parity^(rest===null?delay>>shift:rest>>BigInt(i)))&1n;
    let column=(control<<1n)|bit;
    for(let j=1n;j<ticks;j*=2n)column^=column<<j;
    b=a;a=column&time;
    delay=((delay<<1n)|bit)&space;
    v=(v<<1n)|bit;
  }
  return v;
}

function prepare(records,x,count,small,cycle){
  // Add enough cells to cover the camera at the last read.
  if(small){
    let tail=count+16-records.length;
    let z=extend(BigInt(data.headers[3]),40*(tail-1),40,28);
    for(const [b,d] of records.slice().reverse()){
      z=extend(BigInt(data.headers[2*b+d]),40*tail,40,28,z);
      tail++;
    }
    const origin=3+40*tail;
    z^=BigInt(1-x)<<BigInt(origin-2);
    return row(little(z,origin+3),-origin);
  }
  const {z,length}=encode(records,x,cycle);
  if(!cycle)return row(little(z,length),1-length);
  const m=records.length,extra=482*(count+2-m),origin=3+482*m+extra;
  return row(little(extend(tick(tick(z)),extra,482*m,330*m),origin+3),-origin);
}

export function target(p){
  const small=p.mode==="mini",cycle=p.mode==="supply",empty=p.word==="-"&&small;
  if(!empty&&!/^(?:[01]{2}){1,8}$/.test(p.word))
    throw Error("Enter up to eight pairs of control and target bits."+(small?" Use − for no pairs.":""));
  const records=empty?[]:p.word.match(/../g).map(s=>[...s].map(Number)),m=records.length;
  const n=small?m+5:cycle?m*2+1:m,dt=small?28:330,dx=small?12:152,t0=small||cycle?0:2;
  const seed=prepare(records,p.state,n,small,cycle);
  const i=small?m:0;
  const edit=[t0+dt*i+(small?10:312),-2-dx*i-(small?4:144)];
  const sim=packedOrbit(seed,t0+n*dt,-dx*n-600,540,p.flip?new Map([edit]):undefined);
  const events=[],stages=[];
  if(t0)events.push(point(sim,0,-2,3,[0],"In","Encoded row",
    "The commands and stored targets are already present. Two updates will prepare the first operand.","Seed site"));
  let x=p.state;
  for(let k=0;k<n;k++){
    const t=t0+dt*k,j=-2-dx*k,[b,d]=cycle?records[k%m]:records[k]??[1,1];
    const w=d^(b&x),change=k===i&&p.flip;
    check(sim.cell(t,j)===x);
    const put=(h,s,id,label,info,role)=>{
      const e=point(sim,t+h,j+s,1,[0],id,label,info,role);
      events.push(e);return +e.value;
    };
    put(0,0,k,k?"Reuse output":"Start with X",
      (k?"The previous write has arrived at this site. ":"The initial row supplies this bit. ")+
      (small&&k>=m?"The repeating background supplies control and target 11 from here.":`The next record is ${b}${d}.`),"Operand X");
    const control=put(small?1:70,small?-2:-71,"B",`Control B = ${b}`,
      small?"The next bit enables or blocks the AND term.":"The marked cell holds the complement of the control bit.",small?"Control":"NOT B");
    check(control===(small?b:1-b));
    const stored=put(small?7:228,small?-7:-228,"D",small?"Coded target":"Stored target",
      small?"Here the target is still combined with B. Two ticks reveal the original bit.":"This is the old value. Follow its ray one site to the right per tick.",small?"D XOR B":"Old D");
    check(stored===(small?d^b:d));
    const before=put(small?9:311,small?-5:-145,"Old","Before the write",
      `The target holds ${d}. Only X = 1 together with B = 1 will invert it on the next tick.`,"Old D");
    check(before===d);
    const result=put(small?10:312,small?-4:-144,"New",w===d?"Preserve D":"Toggle D",
      `${d} XOR (${x} AND ${b}) = ${w}. ${change?"The diagnostic changes just this cell after this sample.":"The next operand comes from this write."}`,"Written bit");
    check(result===w);
    const next=sim.cell(t+dt,j-dx);
    check(next===(w^change));
    stages.push({t,j,x,b,d,w,next});
    x=next;
  }
  events.push(point(sim,t0+dt*n,-2-dx*n,1,[0],"Out","Next operand",
    small?"Another 11 record will invert this bit. The supply continues forever.":
    cycle?"The same records keep cycling. The operand is passed from the latest write.":"The last physical output has reached the start of a prepared continuation.","Operand X"));
  return finish(sim,p,events,{span:small?62:96,stages,edit,comparison:t0+dt*(i+1)});
}
